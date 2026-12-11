"""Finite-field checks for the private OOD tuple lemma; no proof-system attack."""
import itertools
import unittest
from fractions import Fraction


class PrivateOodTuple(unittest.TestCase):
    def test_quadratic_collision_bound(self):
        p = 17
        allowed = [x for x in range(1, p) if x not in (1, 4, 13, 16)]
        pairs = list(itertools.combinations(allowed, 2))
        bound = Fraction(2, len(allowed) - 1) ** 2
        for coefficients in itertools.product(range(p), repeat=3):
            if not any(coefficients):
                continue
            roots = {x for x in allowed
                     if sum(c * pow(x, j, p) for j, c in enumerate(coefficients)) % p == 0}
            collisions = sum(x in roots and y in roots for x, y in pairs)
            observed = Fraction(collisions, len(pairs))
            exact = Fraction(len(roots) * (len(roots) - 1),
                             len(allowed) * (len(allowed) - 1))
            self.assertEqual(observed, exact)
            self.assertLessEqual(observed, bound)

    def test_consecutive_private_pad_coordinates_have_full_rank(self):
        p = 17
        for exponent in range(17):
            for x, y in itertools.combinations(range(1, p), 2):
                determinant = (pow(x, exponent, p) * pow(y, exponent + 1, p)
                               - pow(y, exponent, p) * pow(x, exponent + 1, p)) % p
                self.assertNotEqual(determinant, 0)


if __name__ == "__main__":
    unittest.main()
