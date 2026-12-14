from unittest import TestCase
from crossings import step
from decode import word
from full import endpoint, construct


class FullTests(TestCase):
    def test_exact_orbit_and_margin(self):
        for k in range(8,258,2):
            x=7*(1<<(k-3))-1
            for _ in range(k):
                x=step(x)
                self.assertGreater(x,1<<k)
            self.assertEqual(x,endpoint(k))

    def test_all_words_through_nine(self):
        for n in range(10):
            for w in range(1<<n):
                k=construct(w,n)
                self.assertFalse(k%2)
                self.assertLess(k,2*n+8+2*(1<<n))
                v=endpoint(k)
                self.assertEqual(word(v,n),w)
                for _ in range(n):
                    v=step(v)
                    self.assertGreater(v,1<<k)

    def test_full_period_through_sixteen(self):
        for s in range(1,17):
            mod=1<<s
            y=endpoint(8)%mod
            seen=set()
            for _ in range(mod):
                seen.add(y)
                y=(9*y-1)%mod
            self.assertEqual(len(seen),mod)
            self.assertEqual(y,endpoint(8)%mod)
