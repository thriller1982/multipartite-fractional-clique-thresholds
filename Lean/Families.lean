module
public import RowBound
public import Maximum
public import StrictThreshold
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

def Families : Prop := ∀ r : ℕ,3 ≤ r → ∃ C : ℝ,0 ≤ C ∧
  ∀ δ : ℝ,0 < δ → ∀ᶠ m : ℕ in atTop,∀ τ : ℝ,0 ≤ τ → τ ≤ 1 →
    ∃ n : ℕ,0 < n ∧ ∃ A : Cloud r m n C (threshold r-2*τ),
      A.pairing ≤ -τ/(1+τ) ∧ ∀ i j,i ≠ j → A.energy i j ≤ δ^2

theorem stratifiedOfFamilies (h : Families) : Stratified := by
  intro r hr
  obtain ⟨C,hC,hf⟩ := h r hr
  refine ⟨C,hC,strictThreshold hr,fun η hη => ?_⟩
  have hr' : 0 < (r:ℝ) := by exact_mod_cast (show 0 < r by omega)
  let δ := η/(r:ℝ)^2
  have hd : 0 < δ := by unfold δ;positivity
  filter_upwards [hf δ hd,eventually_ge_atTop 1] with m hm hm'
  intro τ ht ht' K hk
  obtain ⟨n,hn,A,hp,he⟩ := hm τ ht ht'
  let _ : NeZero n := ⟨hn.ne'⟩
  let _ : NeZero m := ⟨by omega⟩
  obtain ⟨s,hs⟩ := A.chooseDraw hd.le hk he
  rw [show (r:ℝ)^2*δ = η by unfold δ;field_simp] at hs
  exact ⟨s,hs.trans (add_le_add hp le_rfl)⟩

theorem mainOfFamilies (h : Families) : MainResult := lastStep (stratifiedOfFamilies h)

end Sampling
end Sample
namespace Formula

end Formula
end
end
end Multipartite
