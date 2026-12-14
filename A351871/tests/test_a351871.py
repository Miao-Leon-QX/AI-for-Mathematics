import unittest
from ai_for_math.a351871 import inspect_step, next_term, orbit, scan


class A351871Tests(unittest.TestCase):
    def test_increase_by_one(self):
        s = inspect_step(6, 4)
        self.assertEqual((s["z"], s["next_pair"]), (7, [4, 7]))
        self.assertTrue(s["overshoot_criterion"] and s["odd_cap_preserved"])

    def test_gap_and_odd_cap(self):
        self.assertFalse(inspect_step(6, 10)["exceeds_M"])
        s = inspect_step(3, 9)
        self.assertEqual((s["z"], s["smallest_common_odd_cap"], s["identity_left"]), (7, 9, 9))

    def test_outside_hypotheses(self):
        for a, b, value in [(2, 3, -2), (6, 6, -6)]:
            s = inspect_step(a, b)
            self.assertFalse(s["bound_applies"])
            self.assertEqual(s["identity_left"], value)
            self.assertEqual(s["identity_right"], value)

    def test_full_scan(self):
        s = scan(100)
        self.assertEqual((s["distinct_unordered_pairs"], s["eligible_pairs"]), (4950, 1907))
        self.assertEqual((s["observed_overshoots"], s["predicted_overshoots"]), (49, 49))
        self.assertTrue(s["all_checks_pass"])
        self.assertEqual(scan(1)["distinct_unordered_pairs"], 0)

    def test_ordered_state(self):
        t = orbit(4, 6, 4)
        self.assertEqual(t["states"][-2:], [[14, 10], [10, 14]])
        self.assertIsNone(t["cycle"])
        self.assertEqual(orbit(1, 2, 0)["states"], [[1, 2]])
        self.assertEqual(orbit(1, 2, 3178)["cycle"],
                         {"first_index": 277, "repeat_index": 3178, "period": 2901})

    def test_domain(self):
        for a, b in [(0, 1), (-1, 3), (True, 3), (1.0, 3)]:
            with self.assertRaises(ValueError):
                next_term(a, b)


if __name__ == "__main__":
    unittest.main()
