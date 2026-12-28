module
public import Closest
namespace Multipartite
open Finset Filter Classical
@[expose] public section
noncomputable section
variable {r n m : ℕ}

namespace Transfer
abbrev Labels (r n m : ℕ) := Fin r → Fin m → Fin n
def resample (T : Table r n) (φ : Labels r n m) : Table r m where
  val i x j y := T.val i (φ i x) j (φ j y)
  symm _ _ _ _ := T.symm _ _ _ _
  bounds _ _ _ _ := T.bounds _ _ _ _

def pushMass (φ : Labels r n m) (w : Mass r m) : Mass r n :=
  fun t => ∑ u : Word r m,if (fun i => φ i (u i)) = t then w u else 0

theorem pushPos (φ : Labels r n m) {w : Mass r m} (h : ∀ t,0 ≤ w t) (t) :
    0 ≤ pushMass φ w t := sum_nonneg fun u _ => by split;exact h u;exact le_rfl

theorem pushPair (φ : Labels r n m) (w : Mass r m) (i x j y) :
    pair (pushMass φ w) i x j y =
    ∑ a,∑ b,if φ i a = x ∧ φ j b = y then pair w i a j b else 0 := by
  let q (t : Word r n) := t i = x ∧ t j = y
  let π (u : Word r m) (k) := φ k (u k)
  have aux (t : Word r n) :
      (if t i = x ∧ t j = y then pushMass φ w t else 0) =
        ∑ u,if π u = t then (if q (π u) then w u else 0) else 0 := by
    by_cases ht : q t
    · rw [ite_eq_left ht]
      apply sum_congr rfl
      intro u _
      change (if π u = t then _ else _) = _
      by_cases hu : π u = t <;> simp [hu,ht]
    · rw [ite_eq_right ht,sum_eq_zero]
      intro u _
      by_cases hu : π u = t <;> simp [hu,ht]
  unfold pair
  simp_rw [aux]
  rw [sum_comm]
  simp only [sum_ite_eq,mem_univ,ite_true]
  have eq (a b : Fin m) :
      (if φ i a = x ∧ φ j b = y then ∑ u : Word r m, if u i = a ∧ u j = b then w u else 0 else 0)
      = ∑ u : Word r m,if u i = a ∧ u j = b then (if q (π u) then w u else 0) else 0 := by
    rw [ite_sum_zero]
    apply sum_congr rfl
    intro u _
    by_cases hu : u i = a ∧ u j = b
    · simp [q,π,hu.1,hu.2]
    · simp [hu]
  simp_rw [eq,sum_comm (s := (univ : Finset (Fin m))) (t := (univ : Finset (Word r m)))]
  simp [ite_and]

theorem pushInjective (φ : Labels r n m) (hi : ∀ i,Function.Injective (φ i)) (w : Mass r m)
    (i x j y a b) (hx : φ i a = x) (hy : φ j b = y) :
    pair (pushMass φ w) i x j y = pair w i a j b := by
  rw [pushPair,← hx,← hy]
  simp [(hi i).eq_iff,(hi j).eq_iff,ite_and]

theorem pushMissing (φ : Labels r n m) (w : Mass r m) (i x j y)
    (h : ∀ a b,¬(φ i a = x ∧ φ j b = y)) : pair (pushMass φ w) i x j y = 0 := by
  rw [pushPair];simp [h]

theorem pairLinear {ι : Type} [Fintype ι] (v : ι → Mass r n) (c : ℝ) (i x j y) :
    pair (fun t => c*∑ u,v u t) i x j y = c*∑ u,pair (v u) i x j y := by
  unfold pair
  rw [sum_comm (s := (univ : Finset ι)),mul_sum]
  apply sum_congr rfl
  intro t _
  split <;> simp

end Transfer
end
end
end Multipartite
