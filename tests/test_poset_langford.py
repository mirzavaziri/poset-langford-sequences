import os
import sys
import unittest

sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), '..'))
import poset_langford as L  # noqa: E402


class TestPosetLangford(unittest.TestCase):
    def test_classical_counts(self):
        self.assertEqual([L.solve(L.chain(n))[0] for n in range(3, 8)], [2, 2, 0, 0, 52])

    def test_example_54(self):
        P = L.div_lattice(54)
        self.assertTrue(L.judge(P, L.parse(P, '3 6 18 3 2 54 6 2 9 18 27 1 9 1 54 27')))
        self.assertEqual(L.solve(P)[0], 12)

    def test_parity_and_obstructions(self):
        self.assertFalse(L.parity(L.make(list('abcd'), [(0, 1), (0, 2), (1, 3), (2, 3)])))
        H = L.make(list('abcde'), [(2, 3), (3, 4), (0, 4), (1, 4)])
        self.assertEqual(L.obstruction(H), 'hall')
        self.assertFalse(L.has_sequence(H))

    def test_spiders(self):
        self.assertTrue(L.has_sequence(L.spider([1, 2])))
        self.assertTrue(L.has_sequence(L.spider([2, 4])))
        self.assertFalse(L.has_sequence(L.spider([1, 1])))

    def test_small_posets(self):
        rows, tot = L.table1(5)
        self.assertEqual(rows[-1], (5, 44, 20, 7, 6, 4))
        self.assertEqual(tot[5], 63)

    def test_block_lemma(self):
        for m in (7, 8, 11, 12, 15, 16):
            pos = L.lemma_block_positions(m)
            self.assertEqual(sorted(p for ij in pos.values() for p in ij), list(range(1, 2 * m + 7)))

    def test_quick_run(self):
        L.RESULTS.clear()
        L.run(True)
        self.assertTrue(L.RESULTS and all(L.RESULTS))


if __name__ == '__main__':
    unittest.main()
