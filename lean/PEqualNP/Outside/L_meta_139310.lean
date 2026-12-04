import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_139310_aux

def altSign (k : ℕ) : ℤ :=
  if k % 2 = 1 then -1 else 1

lemma neg_altSign (k : ℕ) : -altSign k = altSign (k + 1) := by
  unfold altSign
  split_ifs with h1 h2 <;> omega

lemma foldl_eq_mapIdx_sum {α : Type} (e : α → Bool) (ds : List α) :
    ∀ (k : ℕ) (total : ℤ),
      (((ds.foldl (fun (acc : ℤ × ℤ) (d : α) =>
          (acc.1 + acc.2 * (if e d = true then 1 else 0), -acc.2)) (total, altSign k)).1 : ℤ) : ℚ) =
        (total : ℚ) +
          ((ds.mapIdx (fun (i : ℕ) (d : α) => (decide ((i + k) % 2 = 1), d))).map
            (fun p : Bool × α => (if p.1 = true then (-1 : ℚ) else 1) *
              (if e p.2 = true then (1 : ℚ) else 0))).sum := by
  induction ds with
  | nil =>
    intro k total
    simp
  | cons a t ih =>
    intro k total
    simp only [List.foldl_cons, List.mapIdx_cons, List.map_cons, List.sum_cons]
    rw [neg_altSign k, ih (k + 1)]
    have hidx : (fun (i : ℕ) (d : α) => (decide ((i + 1 + k) % 2 = 1), d)) =
        (fun (i : ℕ) (d : α) => (decide ((i + (k + 1)) % 2 = 1), d)) := by
      funext i d
      have heq : i + 1 + k = i + (k + 1) := by omega
      rw [heq]
    rw [hidx]
    unfold altSign
    simp only [Nat.zero_add, decide_eq_true_eq]
    split_ifs <;> push_cast <;> ring

end PEqualNP.Outside.L_meta_139310_aux

theorem PEqualNP.Outside.L_meta_139310 : (∀ (α : Type) (e : α → Bool) (ds : List α),
  (((ds.foldl (fun (acc : Int × Int) (d : α) =>
      (acc.1 + acc.2 * (if e d = true then 1 else 0), -acc.2)) (0, 1)).1 : Int) : ℚ) =
    ((ds.mapIdx (fun (i : Nat) (d : α) => (decide (i % 2 = 1), d))).map
      (fun p : Bool × α => (if p.1 = true then (-1 : ℚ) else 1) *
        (if e p.2 = true then (1 : ℚ) else 0))).sum) := by
  intro α e ds
  have h := PEqualNP.Outside.L_meta_139310_aux.foldl_eq_mapIdx_sum e ds 0 0
  simpa [PEqualNP.Outside.L_meta_139310_aux.altSign] using h
