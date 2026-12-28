module
public import Profiles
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

set_option maxHeartbeats 1000000 in
theorem stratified : Stratified := by
  intro r hr
  obtain ⟨C,hC,hSupply⟩ := supplies hr
  refine ⟨2*(8*C),by positivity,strictThreshold hr,fun η hη => ?_⟩
  have hr' : 0 < (r:ℝ) := by exact_mod_cast (show 0 < r by omega)
  let δ := η/(r:ℝ)^2
  have hd : 0 < δ := by unfold δ;positivity
  let d := δ^2/4
  have hd' : 0 < d := by unfold d;positivity
  obtain ⟨l,hl⟩ := coarseExists hSupply hd'
  filter_upwards [smallWidth hd' l,eventually_ge_atTop 1] with m hm hm'
  let _ : NeZero m := ⟨by omega⟩
  intro τ ht ht' K hk
  rcases ht.eq_or_lt with h|h
  · subst τ
    obtain ⟨D,h1,h2⟩ := zeroDraw r m (show 0 ≤ 2*(8*C) by positivity)
      (show threshold r-2*0 ≤ 1 by simpa using threshold_one hr)
    exact ⟨D,by rw [h1,h2];simp;positivity⟩
  obtain ⟨k,hk',hk''⟩ := chooseScale r m h
  obtain ⟨j,hj⟩ := volumeControl r (show 0 ≤ 8*C by positivity) hk'
  obtain ⟨A,ha,P,hp,hq⟩ := hl j (threshold r-τ) (by linarith)
  let _ : NeZero A.n := ⟨A.pos.ne'⟩
  obtain ⟨Q,hPQ,hQ,hV⟩ := hj (Fin A.n) (scaled A) (scaledBound A) (scaledValid A) P
  obtain ⟨L⟩ := layout P m
  have ht0 : τ/2 ∈ Set.Icc (0:ℝ) 1 := ⟨by linarith,by linarith⟩
  let T := moveTable A.cert ht0
  have hf (i a j) (hij : i ≠ j) : threshold r-2*τ ≤ avg T i a j :=
    (by linarith : threshold r-2*τ ≤ A.p-2*(τ/2)).trans (moveFloor A.pos A.cert ht0 i a j hij)
  have hs (i j) (hij : i ≠ j) :
      2*E₂ (fun x y => (systemTile Q T i j x y-systemTile P T i j x y)^2)+2*((2:ℝ)^P.card/m) ≤ δ^2 := by
    have he : E₂ (fun x y => (systemTile Q T i j x y-systemTile P T i j x y)^2) ≤ d :=
      channelDiff A ht0 i j hij hPQ (hq Q hPQ hQ)
    have hw := hm _ hp
    unfold d at he hw
    linarith
  obtain ⟨D,hD⟩ := drawSafe hr L Q T (scaled A) hk' (by positivity : 0 ≤ 8*C)
    (scaledBound A) hV (moveRegular A.cert ht0) hf hd.le hk hs
  rw [show (r:ℝ)^2*δ = η by unfold δ;field_simp] at hD
  have hs' : -τ ≤ -τ/(1+τ) := by
    rw [le_div_iff₀ (by positivity)]
    nlinarith
  exact ⟨D,hD.trans (add_le_add (le_trans (add_le_add (scaledPairing A ht0) hk'') (by linarith)) le_rfl)⟩

theorem fixed : FixedParts := fixedOfStrata stratified

end Sampling
end Sample

theorem uniformLimit : UniformRate := uniformOnly Sample.Sampling.stratified

theorem mainResult : MainResult := lastStep Sample.Sampling.stratified

namespace Sample
namespace Sampling

end Sampling
end Sample
namespace Formula

end Formula
end
end
end Multipartite
