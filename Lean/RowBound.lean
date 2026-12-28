module
public import Cloud
namespace Multipartite
open Finset Filter Classical
@[expose] public section
noncomputable section
variable {r n m : ℕ}

namespace Formula
end Formula
namespace Sample
namespace Sampling
open Formula Real

variable {C p : ℝ}
namespace Cloud
variable (A : Cloud r m n C p)

def rowError (s : Trial r m n) (i : Fin r) (x : Fin m) := ∑ j,|A.deviation s i x j|
def error (s : Trial r m n) := ∑ i,E₀ (A.rowError s i)

theorem errorPos (s : Trial r m n) (i : Fin r) : 0 ≤ E₀ (A.rowError s i) :=
  div_nonneg (sum_nonneg fun x _ => sum_nonneg fun j _ => abs_nonneg _) (by positivity)

def draw (s : Trial r m n) : Draw r m C p where
  T := A.table s
  Y := A.price s
  d i x := A.d i x (s (i,x))
  e := A.rowError s
  error := A.error s
  nonneg := sum_nonneg fun i _ => A.errorPos s i
  floor i x := A.floor i x _
  pos i x := sum_nonneg fun j _ => abs_nonneg (A.deviation s i x j)
  cost i := by rw [sameMean];exact single_le_sum (fun j _ => A.errorPos s j) (mem_univ i)
  rows i x j hij := by
    have h := single_le_sum (s := univ) (f := fun k => |A.deviation s i x k|)
      (fun k _ => abs_nonneg _) (mem_univ j)
    simpa only [deviation,ite_eq_right hij,rowError] using h
  bounded q x y := A.bounded q x _ y _
  valid v := A.valid v (fun i => s (i,v i))

theorem rowBound [NeZero n] [NeZero m] {δ : ℝ} (hd : 0 ≤ δ)
    (hs : ∀ i j,i ≠ j → A.energy i j ≤ δ^2) (i j : Fin r) :
    E₀ (fun x => E₀ fun s => |A.deviation s i x j|) ≤ δ/√(m:ℝ) := by
  by_cases h : i = j
  · subst j
    simp only [deviation,ite_true,abs_zero,constE]
    positivity
  have hp : 0 < (m:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne m)
  apply le_of_sq_le_sq _ (by positivity)
  have h1 := jensen (fun x => E₀ fun s => |A.deviation s i x j|)
  have h2 (x) : 0 ≤ E₀ fun s => |A.deviation s i x j| :=
    div_nonneg (sum_nonneg fun _ _ => abs_nonneg _) (by positivity)
  simp_rw [fun x => abs_of_nonneg (h2 x)] at h1
  refine h1.trans ((monoE fun x => jensen (fun s => A.deviation s i x j)).trans ?_)
  rw [A.expectedSq h,div_pow,sq_sqrt hp.le,div_eq_inv_mul]
  exact mul_le_mul_of_nonneg_left (hs i j h) (by positivity)


theorem expectedError [NeZero n] [NeZero m] {δ : ℝ} (hd : 0 ≤ δ)
    (hs : ∀ i j,i ≠ j → A.energy i j ≤ δ^2) :
    E₀ A.error ≤ (r:ℝ)^2*δ/√(m:ℝ) := by
  unfold error
  rw [sumE _ (fun i s => E₀ (A.rowError s i))]
  refine le_trans (b := ∑ _ : Fin r,∑ _ : Fin r,δ/√(m:ℝ)) (sum_le_sum fun i _ => ?_) ?_
  · rw [commuteE]
    unfold rowError
    simp_rw [fun x : Fin m => sumE univ (fun j s => |A.deviation s i x j|)]
    rw [sumE univ (fun j x => E₀ fun s => |A.deviation s i x j|)]
    exact sum_le_sum fun j _ => A.rowBound hd hs i j
  simp [sq,mul_assoc,mul_div_assoc]

theorem chooseDraw [NeZero n] [NeZero m] {δ K : ℝ} (hd : 0 ≤ δ) (hk : 0 ≤ K)
    (hs : ∀ i j,i ≠ j → A.energy i j ≤ δ^2) :
    ∃ s : Draw r m C p,value s.Y s.T + K*s.error ≤ A.pairing+K*((r:ℝ)^2*δ/√(m:ℝ)) := by
  obtain ⟨s,h⟩ := existsLE fun s => value (A.price s) (A.table s)+K*A.error s
  rw [addE,mulE,A.expectedValue] at h
  exact ⟨A.draw s,h.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left (A.expectedError hd hs) hk))⟩

end Cloud

end Sampling
end Sample
namespace Formula

end Formula
end
end
end Multipartite
