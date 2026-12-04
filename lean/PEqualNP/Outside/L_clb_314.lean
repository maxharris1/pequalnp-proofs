import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_clb_314

private lemma alt_sum_succ (n : Nat) (f : Nat → Int) :
    (Finset.range (n + 2)).sum (fun j => (-1 : Int) ^ j * ((n + 1).choose j : Int) * f j) =
      (Finset.range (n + 1)).sum (fun j => (-1 : Int) ^ j * (n.choose j : Int) * (f j - f (j + 1))) := by
  have h1 :
      (Finset.range (n + 1)).sum (fun j => (-1 : Int) ^ j * (n.choose j : Int) * (f j - f (j + 1))) =
      (Finset.range (n + 1)).sum (fun j => (-1 : Int) ^ j * (n.choose j : Int) * f j) +
      (Finset.range (n + 1)).sum (fun j => (-1 : Int) ^ (j + 1) * (n.choose j : Int) * f (j + 1)) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl ?_
    intro j _
    rw [pow_succ]
    ring
  rw [h1]
  rw [Finset.sum_range_succ' (fun j => (-1 : Int) ^ j * ((n + 1).choose j : Int) * f j) (n + 1)]
  rw [Finset.sum_range_succ' (fun j => (-1 : Int) ^ j * (n.choose j : Int) * f j) n]
  rw [Finset.sum_range_succ (fun j => (-1 : Int) ^ (j + 1) * (n.choose j : Int) * f (j + 1)) n]
  rw [Finset.sum_range_succ (fun j => (-1 : Int) ^ (j + 1) * ((n + 1).choose (j + 1) : Int) * f (j + 1)) n]
  have hmid :
      (Finset.range n).sum (fun j => (-1 : Int) ^ (j + 1) * ((n + 1).choose (j + 1) : Int) * f (j + 1)) =
      (Finset.range n).sum (fun j => (-1 : Int) ^ (j + 1) * (n.choose (j + 1) : Int) * f (j + 1)) +
      (Finset.range n).sum (fun j => (-1 : Int) ^ (j + 1) * (n.choose j : Int) * f (j + 1)) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl ?_
    intro j _
    rw [Nat.choose_succ_succ]
    push_cast
    ring
  rw [hmid]
  simp only [Nat.choose_zero_right, Nat.choose_self]
  ring

private lemma alt_sum_const (n : Nat) (hn : 1 ≤ n) :
    (Finset.range (n + 1)).sum (fun j => (-1 : Int) ^ j * (n.choose j : Int)) = 0 := by
  have h := add_pow (-1 : Int) (1 : Int) n
  have h0 : (-1 + 1 : Int) ^ n = 0 := by
    rw [neg_add_cancel]
    exact zero_pow (by omega)
  rw [h0] at h
  rw [← h.symm]
  refine Finset.sum_congr rfl ?_
  intro j _
  simp only [one_pow, mul_one]

private lemma succ_pow_sub_pow (j p : Nat) :
    ((j : Int) + 1) ^ p - (j : Int) ^ p =
      (Finset.range p).sum (fun k => (p.choose k : Int) * (j : Int) ^ k) := by
  have h := add_pow (j : Int) (1 : Int) p
  rw [Finset.sum_range_succ] at h
  simp only [Nat.choose_self, Nat.sub_self, one_pow, mul_one, Nat.cast_one] at h
  have hsum :
      (Finset.range p).sum (fun k => (j : Int) ^ k * (p.choose k : Int)) =
      (Finset.range p).sum (fun k => (p.choose k : Int) * (j : Int) ^ k) := by
    refine Finset.sum_congr rfl ?_
    intro k _
    ring
  rw [hsum] at h
  linarith

private lemma alt_sum_pow_zero : ∀ (n p : Nat), p < n →
    (Finset.range (n + 1)).sum (fun j => (-1 : Int) ^ j * (n.choose j : Int) * (j : Int) ^ p) = 0
  | 0, _, h => by omega
  | n + 1, 0, _ => by
      have h := alt_sum_const (n + 1) (by omega)
      simpa using h
  | n + 1, p + 1, hp => by
      rw [alt_sum_succ n (fun j => (j : Int) ^ (p + 1))]
      have hrew :
          (Finset.range (n + 1)).sum
            (fun j => (-1 : Int) ^ j * (n.choose j : Int) * ((j : Int) ^ (p + 1) - ((j + 1 : Nat) : Int) ^ (p + 1))) =
          -(Finset.range (p + 1)).sum
            (fun k => ((p + 1).choose k : Int) *
              (Finset.range (n + 1)).sum (fun j => (-1 : Int) ^ j * (n.choose j : Int) * (j : Int) ^ k)) := by
        have h1 :
            (Finset.range (n + 1)).sum
              (fun j => (-1 : Int) ^ j * (n.choose j : Int) * ((j : Int) ^ (p + 1) - ((j + 1 : Nat) : Int) ^ (p + 1))) =
            -(Finset.range (n + 1)).sum
              (fun j => (Finset.range (p + 1)).sum
                (fun k => ((p + 1).choose k : Int) * ((-1 : Int) ^ j * (n.choose j : Int) * (j : Int) ^ k))) := by
          rw [← Finset.sum_neg_distrib]
          refine Finset.sum_congr rfl ?_
          intro j _
          have hs := succ_pow_sub_pow j (p + 1)
          have hcast : ((j + 1 : Nat) : Int) = (j : Int) + 1 := by push_cast; ring
          rw [hcast]
          have hneg : (j : Int) ^ (p + 1) - ((j : Int) + 1) ^ (p + 1) =
              -((Finset.range (p + 1)).sum (fun k => ((p + 1).choose k : Int) * (j : Int) ^ k)) := by
            linarith
          rw [hneg, mul_neg, Finset.mul_sum]
          congr 1
          refine Finset.sum_congr rfl ?_
          intro k _
          ring
        rw [h1, Finset.sum_comm]
        congr 1
        refine Finset.sum_congr rfl ?_
        intro k _
        rw [← Finset.mul_sum]
      rw [hrew]
      have hzero :
          (Finset.range (p + 1)).sum
            (fun k => ((p + 1).choose k : Int) *
              (Finset.range (n + 1)).sum (fun j => (-1 : Int) ^ j * (n.choose j : Int) * (j : Int) ^ k)) = 0 := by
        refine Finset.sum_eq_zero ?_
        intro k hk
        have hklt : k < n := by
          have hk' := Finset.mem_range.mp hk
          omega
        rw [alt_sum_pow_zero n k hklt, mul_zero]
      rw [hzero, neg_zero]

private lemma neg_one_pow_even (j : Nat) (h : j % 2 = 0) : (-1 : Int) ^ j = 1 := by
  have hj : j = 2 * (j / 2) := by omega
  rw [hj, pow_mul]
  norm_num

private lemma neg_one_pow_odd (j : Nat) (h : j % 2 = 1) : (-1 : Int) ^ j = -1 := by
  have hj : j = 2 * (j / 2) + 1 := by omega
  rw [hj, pow_succ, pow_mul]
  norm_num

end PEqualNP.Outside.L_clb_314

theorem PEqualNP.Outside.L_clb_314 : (∀ (r p : Nat), p ≤ r →
  let indices := Finset.range (r + 2)
  let weightedPower := fun j : Nat => ((r + 1).choose j : Int) * (j : Int) ^ p
  (indices.sum (fun j => (-1 : Int) ^ j * weightedPower j) = 0) ∧
  ((indices.filter (fun j => j % 2 = 0)).sum weightedPower =
    (indices.filter (fun j => j % 2 = 1)).sum weightedPower)) := by
  intro r p hpr
  dsimp only
  have halt : (Finset.range (r + 2)).sum
      (fun j => (-1 : Int) ^ j * (((r + 1).choose j : Int) * (j : Int) ^ p)) = 0 := by
    have h := PEqualNP.Outside.L_clb_314.alt_sum_pow_zero (r + 1) p (by omega)
    simpa [mul_assoc] using h
  refine ⟨halt, ?_⟩
  have hsplit := Finset.sum_filter_add_sum_filter_not (Finset.range (r + 2))
    (fun j => j % 2 = 0)
    (fun j => (-1 : Int) ^ j * (((r + 1).choose j : Int) * (j : Int) ^ p))
  rw [halt] at hsplit
  have heven :
      ((Finset.range (r + 2)).filter (fun j => j % 2 = 0)).sum
        (fun j => (-1 : Int) ^ j * (((r + 1).choose j : Int) * (j : Int) ^ p)) =
      ((Finset.range (r + 2)).filter (fun j => j % 2 = 0)).sum
        (fun j => ((r + 1).choose j : Int) * (j : Int) ^ p) := by
    refine Finset.sum_congr rfl ?_
    intro j hj
    have hmod : j % 2 = 0 := (Finset.mem_filter.mp hj).2
    rw [PEqualNP.Outside.L_clb_314.neg_one_pow_even j hmod, one_mul]
  have hfilt :
      (Finset.range (r + 2)).filter (fun j => ¬ j % 2 = 0) =
      (Finset.range (r + 2)).filter (fun j => j % 2 = 1) := by
    ext j
    simp only [Finset.mem_filter]
    constructor <;> intro ⟨h1, h2⟩ <;> exact ⟨h1, by omega⟩
  have hodd :
      ((Finset.range (r + 2)).filter (fun j => ¬ j % 2 = 0)).sum
        (fun j => (-1 : Int) ^ j * (((r + 1).choose j : Int) * (j : Int) ^ p)) =
      -((Finset.range (r + 2)).filter (fun j => j % 2 = 1)).sum
        (fun j => ((r + 1).choose j : Int) * (j : Int) ^ p) := by
    rw [hfilt, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl ?_
    intro j hj
    have hmod : j % 2 = 1 := (Finset.mem_filter.mp hj).2
    rw [PEqualNP.Outside.L_clb_314.neg_one_pow_odd j hmod, neg_one_mul]
  rw [heven, hodd] at hsplit
  linarith
