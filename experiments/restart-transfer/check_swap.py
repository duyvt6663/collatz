"""Finite integer checks. The asymptotic Subspace Theorem estimate is not tested."""
from itertools import product
from random import Random

rows = {"A": (2, 3, 1), "B": (8, 9, 0)}


def affine(word):
    width = scale = 1
    correction = 0
    for row in word:
        w, f, a = rows[row]
        correction = f*correction + width*a
        width *= w
        scale *= f
    return width, scale, correction


def follow(x, word):
    states = [x]
    for row in word:
        w, f, a = rows[row]
        assert x % w == a
        x = (f*x-a)//w
        states.append(x)
    return states


def realize(word):
    v, m, c = affine(word)
    x = 13 + 27*((c-13*m)*pow(27*m, -1, v) % v)
    return follow(x, word)


def swap(word, x, i, j):
    left = i
    while left and word[left-1] == word[j+left-i-1]:
        left -= 1
    right = j+2
    while right < len(word) and word[right] == word[i+right-j]:
        right += 1
    past = affine(word[left:i])[1]
    future = affine(word[j+2:right])[0]
    k, rem = divmod(x[j]-x[i], past)
    assert not rem and k % 2 == 1
    sign = 1 if word[i] == "A" else -1
    assert 27*past*k+sign == 16*(x[j+2]-x[i+2])
    assert (27*past*k+sign) % (16*future) == 0
    gap, exponent = past*k, 0
    while gap % 3 == 0:
        gap //= 3
        exponent += 1
    if gap == 1:
        assert sign == -1 and (exponent+3) % (4*future) == 0


def replacements(rng):
    # Include equal intervening words and independently permuted intervals.
    first = second = ""
    defects = []
    for _ in range(rng.randrange(1, 8)):
        shared = "".join(rng.choices("AB", k=rng.randrange(12)))
        first += shared
        second += shared
        one = "".join(rng.choices("AB", k=rng.randrange(2, 32)))
        two = "".join(rng.sample(one, len(one)))
        if one != two:
            d = affine(two)[2]-affine(one)[2]
            same = next(j for j in range(len(one)) if one[j] != two[j])
            assert abs(d) & -abs(d) == affine(one[:same])[0]
            defects.append((len(first), len(first)+len(one), d))
        first += one
        second += two
    v, m, c = affine(first)
    v2, m2, c2 = affine(second)
    assert (v, m) == (v2, m2)
    delta = sum(affine(first[:i])[0]*affine(first[j:])[1]*d for i, j, d in defects)
    assert delta == c2-c
    x = realize(first+second)
    assert v*(x[-1]-x[len(first)]) == m*(x[len(first)]-x[0])-delta


if __name__ == "__main__":
    total = 0
    for letters in product("AB", repeat=13):
        word = "".join(letters)
        x = realize(word)
        for i in range(12):
            if word[i] == word[i+1]:
                continue
            for j in range(i+1, 12):
                if word[i:i+2] == word[j:j+2][::-1]:
                    swap(word, x, i, j)
                    total += 1
    for q in range(5):
        # On a single orbit BA and AB overlap. Their common future is q B's.
        word = "BAB" + "B"*q
        x = follow(8*3**(4*8**q-3), word)
        swap(word, x, 0, 1)
    rng = Random(4259)
    for _ in range(2000):
        replacements(rng)
    print(total, "swapped pairs, 5 sharp power gaps, 2000 replacement tests")
