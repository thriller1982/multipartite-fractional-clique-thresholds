module
public import DrawSafe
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

variable {C τ : ℝ}

def scaled (A : Supply r C) : Price r A.n := fun q x y => 8*priceOf A.cert.Y q x y

theorem scaledBound (A : Supply r C) (q x y) : |scaled A q x y| ≤ 8*C := by
  rw [scaled,abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 8)]
  exact mul_le_mul_of_nonneg_left (A.bound _) (by norm_num)

theorem scaledValid (A : Supply r C) (v : Word r A.n) :
    0 ≤ ∑ q,factor (scaled A) v q := by
  simp only [factor,scaled,← mul_sum]
  exact mul_nonneg (by norm_num) (validPrice A.cert.valid v)

theorem scaledPairing (A : Supply r C) (ht : τ/2 ∈ Set.Icc (0:ℝ) 1) :
    value (scaled A) (moveTable A.cert ht) ≤ -2*τ := by
  have hn : 0 < (A.n:ℝ) := by exact_mod_cast A.pos
  have hh (T : Table r A.n) : value (scaled A) T = 8*value (priceOf A.cert.Y) T := by
    simp only [value,scaled,mul_assoc,scale,← mul_sum]
  rw [hh,valuePrice,moveContact,mul_div_cancel_right₀ _ (by positivity),
    ← mul_div_assoc,div_le_iff₀ (by linarith [ht.1])]
  nlinarith [ht.1,ht.2]

theorem zeroDraw (r m : ℕ) [NeZero m] (hc : 0 ≤ C) {p : ℝ} (hp : p ≤ 1) :
    ∃ D : Draw r m C p,value D.Y D.T = 0 ∧ D.error = 0 := by
  have hm := NeZero.pos m
  let D : Draw r m C p := {
    T := fullTable r m
    Y := fun _ _ _ => 0
    d := fun _ _ => 1
    e := fun _ _ => 0
    error := 0
    nonneg := le_rfl
    floor := fun _ _ => hp
    pos := fun _ _ => le_rfl
    cost := by simp [mean]
    rows := fun i a j _ => by
      change |1-mean (fun _ : Fin m => 1)| ≤ 0
      rw [const hm];norm_num
    bounded := fun _ _ _ => by simpa using hc
    valid := by simp [feasible] }
  exact ⟨D,by simp [value,D,mean],rfl⟩

theorem smallWidth {d : ℝ} (hd : 0 < d) (l : ℕ) :
    ∀ᶠ m : ℕ in atTop,∀ k : ℕ,k ≤ l → (2:ℝ)^k/m ≤ d := by
  obtain ⟨M,hM⟩ := exists_nat_gt ((2:ℝ)^l/d)
  filter_upwards [eventually_ge_atTop M,eventually_ge_atTop 1] with m hm hp
  intro k hk
  rw [div_le_iff₀ (by positivity)]
  have ha := (div_lt_iff₀ hd).mp (hM.trans_le (show (M:ℝ) ≤ m by exact_mod_cast hm))
  exact (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) hk).trans (by linarith)

end Sampling
end Sample
namespace Formula

end Formula
end
end
end Multipartite
