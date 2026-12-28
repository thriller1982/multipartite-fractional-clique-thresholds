module
public import BoundedPrices
public import Families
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

variable {α : Type} [Fintype α] [Nonempty α]

def soft (k : ℝ) (Y : α → ℝ) : ℝ := -log (E₀ fun x => exp (-k*Y x))/k

theorem expMeanPos (k : ℝ) (Y : α → ℝ) : 0 < E₀ fun x => exp (-k*Y x) := by
  unfold E₀
  have hp : 0 < Fintype.card α := Fintype.card_pos
  exact div_pos (sum_pos (fun _ _ => exp_pos _) univ_nonempty) (by positivity)

theorem softExp {k : ℝ} (hk : 0 < k) (Y : α → ℝ) :
    exp (-k*soft k Y) = E₀ fun x => exp (-k*Y x) := by
  unfold soft
  rw [show ∀ t : ℝ,-k*(-t/k) = t by intro t;field_simp,exp_log (expMeanPos _ _)]

theorem softBound {C k : ℝ} (hk : 0 < k) {Y : α → ℝ} (hy : ∀ x,|Y x| ≤ C) :
    |soft k Y| ≤ C := by
  have h1 : exp (-k*C) ≤ exp (-k*soft k Y) := by
    rw [softExp hk]
    exact (constE (α := α) _).symm.le.trans (monoE fun x =>
      exp_le_exp.mpr (mul_le_mul_of_nonpos_left (abs_le.mp (hy x)).2 (by linarith)))
  have h2 : exp (-k*soft k Y) ≤ exp (-k*(-C)) := by
    rw [softExp hk]
    exact (monoE (g := fun _ => exp (-k*(-C))) fun x =>
      exp_le_exp.mpr (mul_le_mul_of_nonpos_left (abs_le.mp (hy x)).1 (by linarith))).trans_eq (constE _)
  rw [exp_le_exp] at h1 h2
  exact abs_le.mpr ⟨le_of_mul_le_mul_left (by linarith : k*(-C) ≤ k*soft k Y) hk,
    le_of_mul_le_mul_left (by linarith : k*soft k Y ≤ k*C) hk⟩

theorem softLoss {k : ℝ} (hk : 0 < k) (Y X : α → ℝ) (hx : ∀ x,0 ≤ X x ∧ X x ≤ 1) :
    soft k Y * E₀ X ≤ E₀ (fun x => Y x*X x) + 1/k := by
  let z := soft k Y
  let D := E₀ fun x => exp (-k*Y x)
  have hd : 0 < D := expMeanPos k Y
  have h (x) : z*X x ≤ Y x*X x + (1/k/D)*exp (-k*Y x) := by
    have hh := add_one_le_exp (-k*Y x- -k*z)
    rw [exp_sub,show exp (-k*z) = D from softExp hk Y] at hh
    have hu := mul_le_mul_of_nonneg_right hh (hx x).1
    have he := mul_le_of_le_one_right (div_nonneg (exp_pos (-k*Y x)).le hd.le) (hx x).2
    have h0 : k*(z*X x-Y x*X x) ≤ exp (-k*Y x)/D := by linarith [(hx x).1]
    rw [show 1/k/D*exp (-k*Y x) = (exp (-k*Y x)/D)/k by ring]
    exact sub_le_iff_le_add'.mp ((le_div_iff₀' hk).mpr h0)
  have hu := monoE h
  rw [mulE,addE,mulE,show 1/k/D * E₀ (fun x => exp (-k*Y x)) = 1/k from
    div_mul_cancel₀ _ hd.ne'] at hu
  exact hu

theorem softWord {k : ℝ} (hk : 0 < k) (Y : Pair r → α → ℝ) :
    -(∑ q,soft k (Y q)) ≤ 1/k * ∏ q,E₀ (fun x => exp (-k*Y q x)) := by
  simp_rw [← softExp hk]
  rw [← exp_sum,← mul_sum]
  have hh := add_one_le_exp (-k*∑ q,soft k (Y q))
  rw [one_div,← div_eq_inv_mul,le_div_iff₀ hk]
  linarith

end Sampling
end Sample
namespace Formula

end Formula
end
end
end Multipartite
