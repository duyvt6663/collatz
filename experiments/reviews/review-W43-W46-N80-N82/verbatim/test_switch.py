from unittest import TestCase
from switch_search import survivors


def direct(x,n):
    for _ in range(n):
        word=''
        for _ in range(3):
            word+=str(x&1)
            x=(3*x+1)//2 if x&1 else x//2
        if word not in ('101','110') or x%2==0:
            return False
    return True


class TestSwitch(TestCase):
    def test_every_short_odd_ended_switching_prefix_matches_raw_collatz(self):
        for k in range(2,16):
            for n in range((k+1)//3+1,10):
                self.assertEqual(sorted(survivors(k,n)),[x for x in range(1,1<<k,2) if direct(x,n)],(k,n))

    def test_too_short_a_modulus_is_rejected(self):
        with self.assertRaises(ValueError):
            list(survivors(15,4))

    def test_unrestricted_last_block_can_end_even(self):
        from switch_search import next_three
        self.assertEqual(next_three(3),'110')
        self.assertFalse(direct(3,1))
        self.assertTrue(direct(11,1))
