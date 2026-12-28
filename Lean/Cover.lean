module
public import Prices
public import FiniteHull
namespace Multipartite
open Finset Filter Classical
@[expose] public section
noncomputable section
variable {r n m : ℕ}

namespace Formula

open MvPolynomial

theorem aboveW {T : Table r n} (hT : Regular T) {t : ℝ} (ht : t < 1)
    (hw : W r n ≤ t) (ha : ∀ i x j,i ≠ j → t < avg T i x j) : Representable T := by
  let S := insert (1:ℝ) (univ.image (fun p : Fin r × Fin n × Fin r =>
    if p.1 = p.2.2 then 1 else avg T p.1 p.2.1 p.2.2))
  have hs : S.Nonempty := ⟨1,mem_insert_self _ _⟩
  let d := S.min' hs
  have hd : t < d := by
    have h := min'_mem S hs
    rcases mem_insert.mp h with h1|h1
    · unfold d;rw [h1];exact ht
    obtain ⟨⟨i,x,j⟩,_,he⟩ := mem_image.mp h1
    unfold d
    rw [← he]
    split
    · exact ht
    next hne => exact ha _ _ _ hne
  have he (i x j) (hij : i ≠ j) : d ≤ avg T i x j := by
    apply min'_le
    exact mem_insert_of_mem (mem_image.mpr ⟨(i,x,j),mem_univ _,by simp [hij]⟩)
  by_contra h
  have h1 : d ∈ values r n := Or.inr ⟨⟨(W_bounds r n).1.trans (hw.trans hd.le),
    min'_le _ _ (mem_insert_self _ _)⟩,T,hT,he,h⟩
  exact hd.not_ge ((le_csSup ⟨1,valuesBound r n⟩ h1).trans hw)

theorem cover (hr : 3 ≤ r) (hn : 0 < n) {t : ℝ} (ht : t < 1) (hw : W r n ≤ t)
    {z : Word r n → ℝ} (hz : Urn.simplex z) (hf : proj z = z) :
    ∃ w : Label r n → ℝ, Urn.simplex w ∧ ∀ a,eval w (affine t a) = z a := by
  have hh (c : Word r n → ℝ) (hc : ∀ l : Label r n,0 < ∑ a,c a * point t l a) :
      0 ≤ ∑ a,c a*z a := by
    obtain ⟨T,b,hb,hT,ha,he⟩ := normalized hr hn c ht hc
    exact witnessPrice hr hz hf hb he (aboveW hT ht hw ha)
  obtain ⟨w,hs,he⟩ := hullDual (point t) z (pointMass hr hn ht) hz.2 hh
  exact ⟨w,hs,fun a => by simpa [affine] using he a⟩

theorem upperRatio (hr : 3 ≤ r) (hn : 0 < n) {t : ℝ} (ht : t < 1) (hw : W r n ≤ t)
    (x : Mon r n → ℝ)
    (h : ∀ w : Label r n → ℝ, Urn.simplex w →
      (eval w (testPoly (affine t) x))^2 ≤ Q r n * moment (R r n) ((testPoly (affine t) x)^2)) :
    moment (N r n) ((testPoly flatten x)^2) ≤ Q r n * moment (R r n) ((testPoly (affine t) x)^2) := by
  let _ : NeZero n := ⟨hn.ne'⟩
  rw [← cardWord]
  refine (Urn.rangeMoment _ (l := 0) ?_).2
  intro z hz
  rw [map_pow]
  obtain ⟨w,hs,he⟩ := cover hr hn ht hw (flattenSimplex hr hn hz) (flatFixed hr z)
  exact ⟨sq_nonneg _,by simpa only [testPoly,mon,map_sum,map_prod,map_pow,smul_eq_C_mul,
    map_mul,eval_C,he] using h w hs⟩

end Formula
end
end
end Multipartite
