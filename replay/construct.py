"""Build the attaining codes of Section 1 and compare prefixes with suffixes."""
from formula import words


def strict(word, m):
    """Height 2|u| - m wt(u) is zero at the end and positive before it."""
    height = 0
    for i, letter in enumerate(word, 1):
        height += 2 - m * (letter == "1")
        if i < len(word) and height <= 0:
            return False
    return height == 0


def half_word(m, a):
    return "0" * (m - a - 1) + "1" + "0" * (a - 1) + "1"


def families(n):
    """Return the words from the block families and the added concatenations."""
    m = n // 2
    k = m // 2
    s = k // 2
    halves = {a: half_word(m, a) for a in range(1, k + 1)}
    if m % 2:
        base = [w for w in words(n) if strict(w, m)]
        added = [halves[t] + halves[x] for x in range(1, s + 1) for t in range(s + 1, k + 1)]
    else:
        q = "0" * (k - 1) + "1"
        base = [w for w in words(n) if strict(w, m)]
        base += [w + q for w in words(3 * k, 3) if strict(w, m)]
        added = [halves[a] + halves[b] for a in range(1, s + 1) for b in range(s + 1, k + 1)]
    return base, added


def overlaps(code, n):
    """Return the number of comparisons and every equality, self-pairs included."""
    count = 0
    found = []
    for x in code:
        for y in code:
            for j in range(1, n):
                count += 1
                if x[:j] == y[n - j:]:
                    found.append((x, y, j))
    return count, found


def checked_code(n):
    base, added = families(n)
    code = base + added
    if len(set(code)) != len(code):
        raise ValueError(f"repeated word at n={n}")
    if any(len(w) != n or w.count("1") != 4 or set(w) != {"0", "1"} for w in code):
        raise ValueError(f"wrong length, weight or alphabet at n={n}")
    return base, added, *overlaps(code, n)
