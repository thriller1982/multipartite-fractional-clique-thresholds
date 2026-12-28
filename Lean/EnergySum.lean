module
public import TileEnergy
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

variable {α ι : Type} [Fintype α] [Nonempty α] [Fintype ι]

def powerSum (P : Cuts α) (f : ι → α → α → ℝ) := ∑ i,energyOf P (f i)

theorem powerBounds {B : ℝ} {f : ι → α → α → ℝ} (hf : ∀ i x y,|f i x y| ≤ B)
    (P : Cuts α) : 0 ≤ powerSum P f ∧ powerSum P f ≤ Fintype.card ι * B^2 := by
  constructor
  · exact sum_nonneg fun i _ => (const₂ (α := α) _).symm.le.trans
      (mono₂ fun x y => sq_nonneg (tile P (f i) x y))
  have hh (i) : energyOf P (f i) ≤ B^2 := by
    refine (mono₂ (f := fun x y => tile P (f i) x y ^ 2) (g := fun _ _ => B^2) ?_).trans_eq (const₂ _)
    exact fun x y => sq_le_sq' (tileRange (fun x y => abs_le.mp (hf i x y)) P x y).1
      (tileRange (fun x y => abs_le.mp (hf i x y)) P x y).2
  simpa [powerSum] using (sum_le_sum (s := univ) fun i _ => hh i)

theorem variation {P Q : Cuts α} (h : P ⊆ Q) (f : ι → α → α → ℝ) (i : ι) :
    E₂ (fun x y => (tile Q (f i) x y-tile P (f i) x y)^2) ≤ powerSum Q f-powerSum P f := by
  rw [energyDiff h,powerSum,powerSum,← sum_sub_distrib]
  exact single_le_sum (fun j _ => sub_nonneg.mpr (energyMono h (f j))) (mem_univ i)

omit [Fintype α] [Nonempty α] in
theorem stabilize (F : Cuts α → ℝ) {L d : ℝ} (hL : ∀ P,F P ≤ L) (_hd : 0 < d)
    (k : ℕ) (P : Cuts α) (hk : L-F P < k*d) :
    ∃ Q : Cuts α,P ⊆ Q ∧ Q.card ≤ P.card+2*k ∧
      ∀ R : Cuts α,Q ⊆ R → R.card ≤ Q.card+2 → F R-F Q ≤ d := by
  induction k generalizing P with
  | zero => simp at hk;linarith [hL P]
  | succ k ih =>
    by_cases h : ∀ R : Cuts α,P ⊆ R → R.card ≤ P.card+2 → F R-F P ≤ d
    · exact ⟨P,Subset.refl _,by omega,h⟩
    push Not at h
    obtain ⟨R,hr,hc,hg⟩ := h
    push_cast at hk
    obtain ⟨Q,hq,hq',hu⟩ := ih R (by linarith)
    exact ⟨Q,hr.trans hq,by omega,hu⟩

end Sampling
end Sample
namespace Formula

end Formula
end
end
end Multipartite
