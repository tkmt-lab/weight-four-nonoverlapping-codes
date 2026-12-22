"""Evaluate the theorem and count primitive rotation orbits by enumeration."""
from itertools import combinations
from math import comb

LENGTHS = tuple(range(6, 23, 2))


def primitive_orbits(n):
    """P = (binom(n,4) - binom(n/2,2)) / n. Imprimitive words are squares."""
    count, remainder = divmod(comb(n, 4) - comb(n // 2, 2), n)
    if remainder:
        raise ValueError(f"incomplete primitive orbit at n={n}")
    return count


def deficit(n):
    k = n // 4
    return comb(k, 2) - k * k // 4


def maximum(n):
    return primitive_orbits(n) - deficit(n)


def words(n, weight=4):
    for ones in combinations(range(n), weight):
        yield "".join("1" if i in ones else "0" for i in range(n))


def rotations(word):
    return {word[i:] + word[:i] for i in range(len(word))}


def orbits(n):
    """Map each least rotation to its whole orbit, for all words of weight four."""
    result = {}
    for word in words(n):
        orbit = rotations(word)
        result[min(orbit)] = orbit
    return result
