#!/usr/bin/env python3
"""Exact finite checks for the sharpness example after Theorem 28.

This program checks the group arithmetic and exhaustive finite code injectivity.
The proof of injectivity for every length, and the entropy-rate conclusion,
are the written argument in the manuscript. No numerical experiment proves
the infinite claim. Standard library only, no network or file writes.
ChatGPT developed this audit and example under Willy Nilsson's direction.
"""
from itertools import product

E = (frozenset(), ())
ORIGIN = (0, 0, 0)
CODE = ((1,), (2,), (3,), (4,), (1, -2, 3))
ACTION = ((1, 0, 0), (0, 1, 0), (0, 0, 1), (-2, 0, -2))


def reduce_word(word):
    out = []
    for letter in word:
        if out and out[-1] == -letter:
            out.pop()
        else:
            out.append(letter)
    return tuple(out)


def action_vector(word):
    out = [0, 0, 0]
    for letter in word:
        sign = 1 if letter > 0 else -1
        for i, coordinate in enumerate(ACTION[abs(letter) - 1]):
            out[i] += sign * coordinate
    return tuple(out)


def shift(lamps, vector):
    return frozenset(tuple(x + y for x, y in zip(site, vector))
                     for site in lamps)


def multiply(left, right):
    lamps, word = left
    others, suffix = right
    return (lamps ^ shift(others, action_vector(word)),
            reduce_word(word + suffix))


def inverse(element):
    lamps, word = element
    inverse_word = tuple(-x for x in reversed(word))
    return shift(lamps, action_vector(inverse_word)), inverse_word


def run(elements):
    out = E
    for element in elements:
        out = multiply(out, element)
    return out


def decode(word):
    """The inverse code, using the reserved inverse-b marker."""
    out = []
    i = 0
    while i < len(word):
        if word[i:i + 3] == CODE[4]:
            out.append(4)
            i += 3
        elif word[i] in (1, 2, 3, 4):
            out.append(word[i] - 1)
            i += 1
        else:
            raise ValueError("not a coded positive word")
    return tuple(out)


def main():
    pure = tuple((frozenset(), (i,)) for i in (1, 2, 3, 4))
    special = (frozenset({ORIGIN}), CODE[4])
    generators = pure + (special,)
    a, b, c, _ = pure
    lamp = run((special, inverse(c), b, inverse(a)))
    assert lamp == (frozenset({ORIGIN}), ())
    for g in pure[:3] + tuple(inverse(g) for g in pure[:3]):
        assert run((g, lamp, inverse(g))) == (frozenset({action_vector(g[1])}), ())
    for g in generators:
        assert multiply(g, inverse(g)) == multiply(inverse(g), g) == E
    # Uniform mean zero in Q, and positive total free exponent in U.
    vectors = tuple(action_vector(word) for word in CODE)
    assert tuple(sum(vector[i] for vector in vectors) for i in range(3)) == ORIGIN
    assert all(sum(1 if x > 0 else -1 for x in word) == 1 for word in CODE)

    sizes = []
    checked = 0
    for n in range(8):
        quotient_endpoints = set()
        for indices in product(range(5), repeat=n):
            raw = tuple(x for i in indices for x in CODE[i])
            quotient = reduce_word(raw)
            assert quotient == raw  # no cancellation across codewords
            assert decode(quotient) == indices
            quotient_endpoints.add(quotient)
            if n <= 5:
                # Independent semidirect multiplication agrees with the code.
                endpoint = run(generators[i] for i in indices)
                assert endpoint[1] == quotient
            checked += 1
        assert len(quotient_endpoints) == 5 ** n
        sizes.append(len(quotient_endpoints))

    # Negative control: losing the inverse marker destroys same-time injectivity.
    broken = CODE[:4] + ((1, 2, 3),)
    first, second = (4, 0, 1, 2), (0, 1, 2, 4)
    assert first != second
    assert reduce_word(tuple(x for i in first for x in broken[i])) == \
        reduce_word(tuple(x for i in second for x in broken[i]))
    # The full quotient U must be recorded, not merely its acting image Q.
    assert action_vector((1, 2)) == action_vector((2, 1))
    assert reduce_word((1, 2)) != reduce_word((2, 1))
    # Removing the lamp removes the group-generation witness for M.
    empty_special = (frozenset(), CODE[4])
    assert run((empty_special, inverse(c), b, inverse(a))) == E
    print("kernel generator and six neighboring lamp conjugations: PASS")
    print("centered action and semigroup obstruction: PASS")
    print("quotient endpoint counts for n=0..7:", sizes)
    print("exhaustive codewords checked:", checked)
    print("negative controls (marker, action quotient, kernel generator): PASS")
    print("finite cardinalities agree with H(V_n)=H(U_n)=n log 5")
    print("All-length injectivity and the entropy-rate conclusion use the written proof.")


if __name__ == "__main__":
    main()
