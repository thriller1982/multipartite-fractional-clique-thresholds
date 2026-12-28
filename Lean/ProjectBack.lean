module
public import Copies
public import Glue
namespace Multipartite
open Finset Filter Classical
@[expose] public section
noncomputable section
variable {r n m : ℕ}

namespace Transfer

theorem rescale {a x y u v η : ℝ} (ha : 0 ≤ a) (hx : 0 ≤ x) (hxa : x ≤ a)
    (hη : 0 ≤ η) (hsmall : η ≤ 1/2000) (hu : |u-1| ≤ η) (hv : |v-1| ≤ η)
    (he : |y-u*v*x| ≤ u*v*(51*η*a)) : |y-x| ≤ 70*η*a := by
  have h1 := abs_le.mp hu
  have h2 := abs_le.mp hv
  have h3 : 1-2*η ≤ u*v := by nlinarith
  have h4 : u*v ≤ 1+3*η := by nlinarith
  have h5 : u*v ≤ 11/10 := by linarith
  have h6 := mul_le_mul_of_nonneg_right h5 (show 0 ≤ 51*η*a by positivity)
  have h7 := mul_le_mul_of_nonneg_right h3 hx
  have h8 := mul_le_mul_of_nonneg_right h4 hx
  have h9 := mul_le_mul_of_nonneg_left hxa hη
  have h10 := mul_nonneg hη ha
  have h11 := abs_le.mp he
  exact abs_le.mpr ⟨by linarith,by linarith⟩

theorem projectBack {A X : Table r n} {η : ℝ} (hη : 0 ≤ η) (hsmall : η ≤ 1/2000)
    (hdom : ∀ i x j y,i ≠ j → X.val i x j y ≤ A.val i x j y)
    (f : Fin m → Fin n) (hf : ∀ x,|freq f x-1| ≤ η)
    (h : Near (resample A (fun _ => f)) (resample X (fun _ => f)) (51*η)) :
    Approximates A X η := by
  obtain ⟨w,hw,he⟩ := h
  let c := ((n:ℝ)/m)^2
  have hc : 0 ≤ c := sq_nonneg _
  let v := pushMass (fun _ => f) w
  refine ⟨fun t => c*v t,fun t => mul_nonneg hc (pushPos _ hw _),?_⟩
  intro i x j y hij
  refine rescale (A.bounds _ _ _ _).1 (X.bounds _ _ _ _).1 (hdom i x j y hij)
    hη hsmall (hf x) (hf y) ?_
  have h1 (a b : Fin m) :
      |(if f a = x ∧ f b = y then pair w i a j b else 0) -
       (if f a = x ∧ f b = y then X.val i x j y else 0)| ≤
       if f a = x ∧ f b = y then 51*η*A.val i x j y else 0 := by
    split
    next hh => simpa [resample,hh.1,hh.2] using he i a j b hij
    simp
  have hh := (abs_sum_le_sum_abs _ _).trans (sum_le_sum (s := univ) fun a _ =>
    (abs_sum_le_sum_abs _ _).trans (sum_le_sum (s := univ) fun b _ => h1 a b))
  simp_rw [sum_sub_distrib] at hh
  rw [fiberPair,fiberPair] at hh
  have heq : pair (fun t => c*v t) i x j y = c * pair v i x j y := by
    unfold pair;rw [mul_sum]
    exact sum_congr rfl fun t _ => by split <;> simp
  have fac (z : ℝ) : freq f x*freq f y*z = c*(count f x*(count f y*z)) := by
    unfold c freq;ring
  rw [heq,fac,fac,← mul_sub,abs_mul,abs_of_nonneg hc]
  unfold v
  rw [pushPair]
  exact mul_le_mul_of_nonneg_left hh hc

end Transfer
end
end
end Multipartite
