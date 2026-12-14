import unittest
from bounds import estimate

class MinimumTests(unittest.TestCase):
    def test_depth_1053_has_thousands_of_separated_minima(self):
        result=estimate(1053)
        self.assertGreater(result.count,10000)
        self.assertGreater(result.spacing,1300000)
    def test_depth_83_has_over_one_million(self):
        self.assertGreater(estimate(83).count,1000000)
    def test_even_deep_minima_are_forced(self):
        self.assertGreater(estimate(24726).count,20)
if __name__=='__main__':unittest.main()
