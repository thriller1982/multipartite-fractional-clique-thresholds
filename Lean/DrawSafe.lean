module
public import PriceMean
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

variable {P : Cuts (Fin n)} {C k K p δ : ℝ}

def loss (r m : ℕ) (k : ℝ) := (Fintype.card (Pair r):ℝ)*(1/k+Fintype.card (Word r m)*(1/k*2))

theorem chooseScale (r m : ℕ) {t : ℝ} (ht : 0 < t) :
    ∃ k : ℝ,0 < k ∧ loss r m k ≤ t := by
  let a := (Fintype.card (Pair r):ℝ)*(1+Fintype.card (Word r m)*2)
  let k := (a+1)/t
  have hk : 0 < k := by unfold k a;positivity
  refine ⟨k,hk,?_⟩
  rw [show loss r m k = a/k by unfold loss a;ring,div_le_iff₀ hk]
  unfold k
  rw [mul_div_cancel₀ _ ht.ne']
  linarith

set_option maxHeartbeats 800000 in
theorem drawSafe [NeZero n] [NeZero m] (hr : 3 ≤ r) (L : Plan m n P) (Q : Cuts (Fin n))
    (T : Table r n) (Y : Price r n) (hk : 0 < k) (hc : 0 ≤ C)
    (hy : ∀ q a b,|Y q a b| ≤ C) (hv : volume (tiled Q (expPrice k Y)) ≤ 2)
    (ht : Regular T) (hf : ∀ i a j,i ≠ j → p ≤ avg T i a j)
    (hd : 0 ≤ δ) (hK : 0 ≤ K)
    (hs : ∀ i j,i ≠ j → 2*E₂ (fun x y => (systemTile Q T i j x y-systemTile P T i j x y)^2)+
      2*((2:ℝ)^P.card/m) ≤ δ^2) :
    ∃ s : Draw r m (2*C) p,value s.Y s.T+K*s.error ≤
      value Y T+loss r m k+K*((r:ℝ)^2*δ/√(m:ℝ)) := by
  let A := population hr L Q T ht hf
  have hu : ∀ i j,i ≠ j → A.energy i j ≤ δ^2 := fun i j h =>
    (populationEnergy hr L Q T ht hf i j).trans (hs i j h)
  have h1 := A.expectedError hd hu
  have h2 := priceBudget hr L Q T Y hk hc hv ht hf
  obtain ⟨s,h⟩ := existsLE fun s => value (safe L Q Y C k s) (A.table s)+K*A.error s
  rw [addE,mulE] at h
  obtain ⟨hb,hf'⟩ := safeBounds L Q Y hc hy hk s
  let D : Draw r m (2*C) p := { A.draw s with
    Y := safe L Q Y C k s
    bounded := hb
    valid := hf' }
  exact ⟨D,h.trans (add_le_add h2 (mul_le_mul_of_nonneg_left h1 hK))⟩

end Sampling
end Sample
namespace Formula

end Formula
end
end
end Multipartite
