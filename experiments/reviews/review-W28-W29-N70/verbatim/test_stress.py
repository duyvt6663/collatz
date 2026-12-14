import subprocess
import unittest
from crossings import frontier
from stress import scan_records, lifts


class StressTests(unittest.TestCase):
    def test_native_counter_matches_compressed_graph(self):
        rows=subprocess.check_output(['./stress','20'],text=True).splitlines()
        self.assertEqual(len(rows),19)
        for row in rows:
            k,*counts=map(int,row.split())
            self.assertEqual(counts,frontier(k)[0])

    def test_long_rises_are_checked_by_raw_steps(self):
        self.assertTrue(lifts(32)[0]>0)
