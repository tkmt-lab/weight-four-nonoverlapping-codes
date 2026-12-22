"""Finite checks at lengths 6, 14, 8 and 12."""
from itertools import combinations, product

from construct import half_word, overlaps, strict
from formula import orbits, words


def length_six():
    """Examine every subset of the 15 words, the empty one included."""
    n = 6
    layer = list(words(n))
    bad = [0] * len(layer)
    for i, x in enumerate(layer):
        for j, y in enumerate(layer):
            if any(x[:d] == y[n - d:] for d in range(1, n)):
                bad[i] |= 1 << j
    sizes = {}
    for mask in range(1 << len(layer)):
        members = [i for i in range(len(layer)) if mask >> i & 1]
        if all(not bad[i] & mask for i in members):
            sizes.setdefault(len(members), []).append([layer[i] for i in members])
    best = max(sizes)
    return {"words": len(layer), "subsets": 1 << len(layer),
            "admissible": sum(map(len, sizes.values())),
            "maximum": best, "maximum_sets": sizes[best]}


def length_fourteen():
    """Count orbits and strict words, then try all splits of the half-words."""
    n, m, k = 14, 7, 3
    primitive = sum(len(orbit) == n for orbit in orbits(n).values())
    full = [w for w in words(n) if strict(w, m)]
    half = [w for w in words(m, 2) if strict(w, m)]
    if sorted(half) != sorted(half_word(m, a) for a in range(1, k + 1)):
        raise ValueError("strict half-words differ from H_a")
    sizes = []
    for mask in range(1 << len(half)):
        left = [w for i, w in enumerate(half) if mask >> i & 1]
        right = [w for i, w in enumerate(half) if not mask >> i & 1]
        code = full + [x + y for x in left for y in right]
        if len(set(code)) != len(code) or overlaps(code, n)[1]:
            raise ValueError(f"split {mask} is not admissible")
        sizes.append(len(code))
    return {"primitive": primitive, "strict": len(full), "half": len(half),
            "splits": len(sizes), "best": max(sizes),
            "attaining": sizes.count(max(sizes))}


def orbit_bound(n):
    """Bound every admissible code by primitive orbits, with an obstruction.

    An admissible code has at most one word per primitive orbit and none in the
    others. In a nonempty one all words start with the same letter. If for
    either first letter some three orbits cannot be represented together, the
    bound drops by one.
    """
    classes = orbits(n)
    primitive = {key: orbit for key, orbit in classes.items() if len(orbit) == n}
    result = {"words": sum(map(len, classes.values())), "primitive": len(primitive),
              "bound": len(primitive), "blocked": []}

    def clash(x, y):
        return any(x[:j] == y[n - j:] for j in range(1, n))

    blocked = []
    for first in "01":
        usable = {key: [w for w in sorted(orbit) if w[0] == first and not clash(w, w)]
                  for key, orbit in primitive.items()}
        for keys in combinations(sorted(usable), 3):
            choices = list(product(*(usable[key] for key in keys)))
            if all(any(clash(x, y) for x in choice for y in choice if x != y)
                   for choice in choices):
                blocked.append((first, keys, len(choices)))
                break
    if len(blocked) == 2:
        result["bound"] -= 1
        result["blocked"] = blocked
    return result
