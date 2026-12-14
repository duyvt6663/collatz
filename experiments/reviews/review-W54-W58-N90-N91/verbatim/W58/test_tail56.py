import unittest
from tail56 import minimum,brute,digits
class TestTail(unittest.TestCase):
    def test_all_pairs_modulo_64(self):
        self.assertEqual([x for x in range(64) if digits(x,2) is not None],[7,56,63])
    def test_against_direct_binary_lifts(self):
        for k in range(1,21):
            x=minimum(k)
            self.assertIsNotNone(digits(x,k))
            self.assertEqual(x,brute(k))
