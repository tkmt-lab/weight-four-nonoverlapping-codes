"""Check the distribution, rerun the finite computations and compare the texts.

The PDF comparison is a separate last stage. The PDF is required.
Only the text comparison is skipped if pdftotext is unavailable.
"""
import hashlib
import json
from pathlib import Path
import re
import shutil
import subprocess
import sys
import tempfile

ROOT = Path(__file__).resolve().parent
IDS = ["even-maximum", "lean-rotation", "lean-partition", "paper-4k",
       "finite-6-14", "finite-8-12", "attribution", "finite-nine"]
CLAIM_FIELDS = {"id", "assumptions", "statement", "scope", "not_claimed", "evidence", "location"}
FIXED_FILES = {
    ".github/workflows/check.yml", ".gitignore", ".zenodo.json", "AGENTS.md", "CC-BY-4.0.txt",
    "CHANGELOG.md", "CITATION.cff", "LICENSE", "LICENSE-NOTICE.txt", "PROVENANCE.json", "README.md",
    "TABLES.md", "VERIFICATION-RECORD.md", "check_packet.py", "claims.json", "formal/README.md",
    "formal/RECORDED.sha256", "formal/lean-toolchain", "formal/partition/ORDER", "formal/verify.sh",
    "changes.md", "paper.pdf", "paper.tex", "replay/construct.py", "replay/formula.py", "replay/run.py", "replay/small.py"}
LEAN_FILES = 57
FORMULA = r"""\[
 M=P-\binom{k}{2}+\left\lfloor \frac{k^2}{4}\right\rfloor,\qquad
 P=\frac{\binom{n}{4}-\binom{m}{2}}{n}.
\]"""


def require(ok, why):
    if not ok:
        raise ValueError(why)


def unique(items):
    result = {}
    for key, value in items:
        require(key not in result, f"duplicate key {key}")
        result[key] = value
    return result


def load_json(path):
    return json.loads(path.read_text(encoding="utf-8"), object_pairs_hook=unique)


def flat(text):
    return " ".join(text.split())


def digest(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def hash_list(path):
    rows = []
    for line in path.read_text(encoding="utf-8").splitlines():
        item = re.fullmatch(r"([0-9a-f]{64})  ([.a-zA-Z0-9_/-]+)", line)
        require(item, f"invalid line in {path.name}")
        rows.append((item[2], item[1]))
    require(rows, f"empty {path.name}")
    return unique(rows)


def inventory():
    hashes = hash_list(ROOT / "MANIFEST.sha256")
    files = {}
    for path in ROOT.rglob("*"):
        rel = path.relative_to(ROOT)
        if rel.parts[0] == ".git" or rel.as_posix() == "MANIFEST.sha256":
            continue
        require(not path.is_symlink(), f"symlink {rel}")
        if not path.is_dir():
            require(path.is_file(), f"unexpected file type {rel}")
            files[rel.as_posix()] = path
    odd = sorted(hashes.keys() ^ files.keys())
    require(not odd, f"missing or unregistered files: {', '.join(odd)}")
    lean = {n for n in files if n.startswith("formal/") and n.endswith(".lean")}
    odd = sorted((files.keys() - lean) ^ FIXED_FILES)
    require(not odd, f"files differ from the fixed list: {', '.join(odd)}")
    require(list(hashes) == sorted(files), "manifest order")
    listed = load_json(ROOT / "PROVENANCE.json")["files"]
    require(listed == sorted(set(files) - {"PROVENANCE.json"}), "PROVENANCE.json file list")
    for name, path in files.items():
        require(digest(path) == hashes[name], f"digest mismatch {name}")
    return hashes, files


def check_claims(document, files, tex):
    require(set(document) == {"version", "status", "title", "model", "statements", "claims"},
            "claims.json top-level keys")
    require([c.get("id") for c in document["claims"]] == IDS, "claim identifiers")
    for claim in document["claims"]:
        name = claim["id"]
        extra = {"rows"} if name == "finite-nine" else set()
        require(set(claim) == CLAIM_FIELDS | extra, f"fields of {name}")
        for key in CLAIM_FIELDS - {"evidence"}:
            require(isinstance(claim[key], str) and claim[key].strip(), f"empty {key} in {name}")
        require(tex.count(r"\label{" + claim["location"] + "}") == 1, f"location of {name}")
        require(isinstance(claim["evidence"], list) and claim["evidence"], f"evidence of {name}")
        for item in claim["evidence"]:
            require(set(item) == {"range", "type", "lean", "files"}, f"evidence fields of {name}")
            require(item["files"] and set(item["files"]) <= files.keys(), f"evidence files of {name}")
            formal = any(f.startswith("formal/") for f in item["files"])
            checked = "Type-checked with official Lean 4.19.0 on 22 December 2026."
            require(item["lean"] == checked if formal else item["lean"].startswith("None"),
                    f"Lean status of {name}")
            require(not formal or item["range"] == "n = 4k+2, k >= 1", f"Lean range of {name}")


def check_formal(hashes):
    """Tie the Lean sources to the digests kept with the earlier build records."""
    recorded = hash_list(ROOT / "formal/RECORDED.sha256")
    require(len(recorded) == LEAN_FILES, "number of recorded Lean sources")
    actual = {name.removeprefix("formal/"): value for name, value in hashes.items()
              if name.endswith(".lean")}
    require(recorded == actual, "Lean sources differ from the recorded digests")
    order = (ROOT / "formal/partition/ORDER").read_text(encoding="utf-8").split()
    modules = {Path(n).stem for n in recorded if n.startswith("partition/")}
    require(len(order) == len(modules) and set(order) == modules, "build order")
    return len(recorded)


def measured(data):
    """Texts that the distribution must contain, made from the rerun."""
    nine = [(row["n"], row["maximum"]) for row in data["nine"]]
    comparisons = {row["n"]: row["comparisons"] for row in data["nine"]}
    overlaps = {row["n"]: row["overlaps"] for row in data["nine"]}
    maxima = dict(nine)
    six, big, low, high = data["six"], data["fourteen"], data["bounds"]["8"], data["bounds"]["12"]
    require(len(six["maximum_sets"]) == 2 and overlaps[8] == overlaps[12] == 0, "small cases")
    tex = {
        "formula": FORMULA,
        "nine": "\n".join([r"\begin{tabular}{rr}", r"\toprule",
                           r"$n$ & Maximum number of words \\", r"\midrule",
                           *(rf"{n} & {v} \\" for n, v in nine), r"\bottomrule", r"\end{tabular}"]),
        "small": f"At length 6 it examined all subsets of the {six['words']} words and found exactly two maximum sets.\n"
                 f"At length 14 it compared the {big['primitive']} primitive orbits, the {big['strict']} strict full-length blocks and the {big['half']} half-words.\n"
                 f"The maximum at length 14 is {big['best']}, and different splits of the half-words give different attaining sets.",
        "orbits": f"It compared the classification by rotation of all {low['words']} and {high['words']} words of weight 4, respectively, and the upper bounds.\n"
                  f"For the attaining code at each length it made {comparisons[8]:,} and {comparisons[12]:,} comparisons, including self-pairs, and found {overlaps[8]} equalities of a prefix and a suffix in both cases.",
    }
    claims = {
        "finite-6-14": f"At length 6, among all subsets of the {six['words']} words the maximum is {six['maximum']} and exactly {len(six['maximum_sets'])} sets attain it. "
                       f"At length 14 there are {big['primitive']} primitive orbits, {big['strict']} strict full-length words and {big['half']} strict half-words. "
                       f"Of the {big['splits']} splits of the half-words, {big['attaining']} attain {big['best']} words, and the general upper bound is also {maxima[14]}.",
        "finite-8-12": f"At length 8 there are {low['primitive']} primitive orbits and the maximum is {low['bound']} words. "
                       f"At length 12 there are {high['primitive']} primitive orbits and the maximum is {high['bound']} words. "
                       f"Comparing all ordered pairs of the attaining words at all proper lengths takes {comparisons[8]:,} comparisons at length 8 and {comparisons[12]:,} at length 12, with {overlaps[8]} overlaps.",
    }
    readme = "\n".join(["| n | Maximum number of words |", "|---:|---:|",
                        *(f"| {n} | {v} |" for n, v in nine)])
    return nine, tex, claims, readme


def check_tex(tex, expected):
    tags = re.findall(r"^% (begin|end) (\S+)$", tex, re.M)
    require(tags == [(edge, key) for key in expected for edge in ("begin", "end")],
            "missing, duplicate or unknown TeX passage")
    for key, text in expected.items():
        actual = tex.split(f"% begin {key}\n")[1].split(f"\n% end {key}\n")[0]
        require(actual == text, f"TeX passage {key} differs from the computation")


def check_texts(files, document, nine, claims, readme_table):
    by_id = {claim["id"]: claim for claim in document["claims"]}
    rows = [(row["n"], row["maximum"]) for row in by_id["finite-nine"]["rows"]]
    for (n, value), (m, computed) in zip(rows, nine):
        require(n == m and value == computed, f"claims.json n={n}: registered {value}, computed {computed}")
    require(len(rows) == len(nine), "claims.json number of rows")
    for name, text in claims.items():
        require(by_id[name]["statement"] == text, f"claims.json {name} differs from the computation")
    readme = files["README.md"].read_text(encoding="utf-8")
    zenodo = load_json(files[".zenodo.json"])
    record = files["VERIFICATION-RECORD.md"].read_text(encoding="utf-8")
    require(readme.count(readme_table) == 1, "README.md table differs from the computation")
    statements = document["statements"]
    require(set(statements) == {"result", "lean", "literature", "not_claimed"}, "statement keys")
    for key, text in statements.items():
        for name, body in (("README.md", readme), (".zenodo.json", zenodo["description"]),
                           ("VERIFICATION-RECORD.md", record)):
            require(flat(body).count(text) == 1, f"{name}: statement {key} differs from claims.json")
    title, version = document["title"], document["version"]
    tex = files["paper.tex"].read_text(encoding="utf-8")
    require("pdftitle={" + title + "}" in tex, "title in paper.tex")
    require(readme.startswith(f"# {title}\n"), "title in README.md")
    require(zenodo["title"] == title and zenodo["version"] == version, "title or version in .zenodo.json")
    cff = files["CITATION.cff"].read_text(encoding="utf-8")
    require(cff.count(f'title: "{title}"') == 2 and f'version: "{version}"' in cff, "CITATION.cff")
    provenance = load_json(files["PROVENANCE.json"])
    require(provenance["title"] == title and provenance["version"] == version, "PROVENANCE.json")
    require(document["status"] == provenance["status"] == "released" and version == "1.0.0",
            "release status or version")
    date = "2026-12-28"
    require(zenodo["publication_date"] == provenance["publication_date"] == date
            and f"date-released: {date}" in cff and f"Published {date}" in readme,
            "publication date")
    require("They are not external peer review" in flat(record), "internal review status")
    disclosure = flat(record.split("## Use of AI\n", 1)[1])
    for name, body in (("paper.tex", tex), ("README.md", readme),
                       (".zenodo.json", zenodo["description"])):
        require(disclosure and flat(body).count(disclosure) == 1, f"{name}: AI disclosure")


def check_pdf(files, nine):
    """Return None if the PDF text agrees, otherwise the reason for skipping."""
    tool = shutil.which("pdftotext")
    if tool is None:
        return "pdftotext is not installed"
    with tempfile.TemporaryDirectory() as temp:
        output = Path(temp) / "layout.txt"
        subprocess.run([tool, "-layout", str(files["paper.pdf"]), str(output)], check=True)
        text = output.read_text(encoding="utf-8")
    require("??" not in text and "\ufffd" not in text, "PDF has unresolved text")
    lines = [flat(line) for line in text.splitlines() if line.strip()]
    header = "n Maximum number of words"
    require(lines.count(header) == 1, "PDF table header")
    start = lines.index(header) + 1
    require(lines[start:start + len(nine)] == [f"{n} {v}" for n, v in nine], "PDF table rows")
    return None


def main():
    hashes, files = inventory()
    tex = files["paper.tex"].read_text(encoding="utf-8")
    document = load_json(files["claims.json"])
    check_claims(document, files, tex)
    print(f"Files {len(files)} OK, claims {len(IDS)} OK", flush=True)
    print(f"Lean sources {check_formal(hashes)} match the recorded digests (not type-checked here)", flush=True)
    mode = "-OB" if sys.flags.optimize else "-B"
    run = [sys.executable, mode, str(ROOT / "replay/run.py")]
    table = subprocess.run(run, cwd=ROOT, check=True, capture_output=True, text=True, encoding="utf-8").stdout
    require(table == files["TABLES.md"].read_text(encoding="utf-8"), "TABLES.md differs from the rerun")
    data = json.loads(subprocess.run(run + ["--json"], cwd=ROOT, check=True, capture_output=True,
                                     text=True, encoding="utf-8").stdout)
    nine, passages, claims, readme = measured(data)
    require([n for n, _ in nine] == list(range(6, 23, 2)), "lengths in the rerun")
    check_tex(tex, passages)
    check_texts(files, document, nine, claims, readme)
    print("Finite computations and texts OK, 9 lengths", flush=True)
    skipped = check_pdf(files, nine)
    print("PDF text OK" if skipped is None else f"SKIP PDF text: {skipped}")
    require(inventory() == (hashes, files), "distribution changed during the check")
    print("PASS all stages" if skipped is None else "PASS except the skipped PDF stage")


if __name__ == "__main__":
    try:
        main()
    except (ValueError, OSError, KeyError, IndexError, TypeError, AttributeError,
            subprocess.SubprocessError) as error:
        detail = getattr(error, "stderr", None)
        sys.exit(f"FAIL {error}" + (f"\n{detail}" if detail else ""))
