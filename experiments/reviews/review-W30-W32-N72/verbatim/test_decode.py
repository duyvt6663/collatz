from collections import defaultdict
from unittest import TestCase
from crossings import step
from decode import starts, routes, word, lift, cut


def brute(k):
    B=1<<k
    for x in range(1,B):
        y=x
        for _ in range(k):
            y=step(y)
            if y<=B:break
        else:yield x,y


class DecodeTests(TestCase):
    def test_all_parity_words_invert_correctly(self):
        for n in range(11):
            self.assertEqual([lift(word(y,n),n) for y in range(1<<n)],list(range(1<<n)))

    def test_all_short_tails_including_empty_buckets(self):
        for k in range(2,11):
            for s in range(k+1):
                expect=defaultdict(list)
                for x,y in brute(k):
                    expect[y%(1<<s)].append((x,y))
                for r in range(1<<s):
                    got=sorted(routes(k,s,r))
                    self.assertEqual(got,expect[r],(k,s,r))
                    self.assertLessEqual(len(set(y for x,y in got)),1<<(k-cut(k,s)))

    def test_long_tails_and_the_boundary_case(self):
        for k in range(2,16):
            s=(3**k).bit_length()
            for x,y in brute(k):
                self.assertIn((x,y),routes(k,s,y))
                self.assertIn(x,starts(k,y))
        self.assertEqual(list(routes(29,35,84119225435%(1<<35))),[(479707247,84119225435)])
