module
public import Rounding
public import Reduction
import Mathlib.Order.Interval.Finset.Fin
namespace Multipartite
open Finset Filter Classical
@[expose] public section
noncomputable section
variable {r n m : ℕ}

def blue (x : Fin n) : Prop := x.val < n/2
def same (x y : Fin n) : ℝ := if blue x ↔ blue y then 1 else 0
def witness (r n : ℕ) : Table r n where
  val _ x _ y := 1-0.55*same x y
  symm _ x _ y := by simp [same,iff_comm]
  bounds _ x _ y := by unfold same; split <;> norm_num

theorem sameCount (hn : 64 ≤ n) (x : Fin n) : ∑ y,same x y ≤ 0.52*n := by
  let b : Fin n := ⟨n/2,by omega⟩
  have h1 : (univ.filter (fun y : Fin n => (blue x ↔ blue y))).card ≤ n/2+1 := by
    by_cases h : blue x
    · have eq : univ.filter (fun y : Fin n => (blue x ↔ blue y)) = Iio b := by
        ext y; simp [h]; rfl
      rw [eq,Fin.card_Iio]; unfold b; simp
    · have eq : univ.filter (fun y : Fin n => (blue x ↔ blue y)) = Ici b := by
        ext y; simp [blue,show ¬x.val < n/2 from h,not_lt]; rfl
      rw [eq,Fin.card_Ici]; unfold b; simp; omega
  unfold same
  rw [← sum_filter,sum_const,nsmul_eq_mul,mul_one]
  have h2 : (((univ.filter (fun y : Fin n => (blue x ↔ blue y))).card) : ℝ) ≤
      ((n/2 : ℕ):ℝ)+1 := by exact_mod_cast h1
  have h3 : 2*((n/2 : ℕ):ℝ) ≤ (n:ℝ) := by exact_mod_cast (show 2*(n/2) ≤ n by omega)
  linarith [show (64:ℝ) ≤ n by exact_mod_cast hn]

theorem witnessRow (hn : 64 ≤ n) (i : Fin r) (x : Fin n) (j : Fin r) :
    0.71*(n:ℝ) ≤ ∑ y,(witness r n).val i x j y := by
  simp only [witness,sum_sub_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,← mul_sum]
  linarith [sameCount hn x,Nat.cast_nonneg (α := ℝ) n]

theorem witnessCost (hn : 64 ≤ n) (i : Fin r) (x : Fin n) (j : Fin r) :
    ∑ y,same x y*(witness r n).val i x j y ≤ 0.234*n := by
  have h (y : Fin n) : same x y*(witness r n).val i x j y = 0.45*same x y := by
    simp only [witness,same]; split <;> norm_num
  simp_rw [h,← mul_sum]
  linarith [sameCount hn x]

theorem evaluatePair (T : Table r n) (w : Word r n → ℝ) (i j : Fin r)
    (he : ∀ x y,(∑ t : Word r n, if t i = x ∧ t j = y then w t else 0) = T.val i x j y)
    (c : Fin n → Fin n → ℝ) :
    ∑ t,c (t i) (t j)*w t = ∑ x,∑ y,c x y*T.val i x j y := by
  simp_rw [← he,mul_sum]
  simp_rw [sum_comm (s := (univ : Finset (Fin n))) (t := (univ : Finset (Word r n)))]
  simp [mul_ite,ite_and]

theorem witnessBad (hr : 3 ≤ r) (hn : 64 ≤ n) : ¬Representable (witness r n) := by
  rintro ⟨w,hw,he⟩
  let i : Fin r := ⟨0,by omega⟩
  let j : Fin r := ⟨1,by omega⟩
  let k : Fin r := ⟨2,by omega⟩
  have ij : i ≠ j := by simp [i,j,Fin.ext_iff]
  have ik : i ≠ k := by simp [i,k,Fin.ext_iff]
  have jk : j ≠ k := by simp [j,k,Fin.ext_iff]
  have bound (a b : Fin r) (h : a ≠ b) :
      ∑ t,same (t a) (t b)*w t ≤ (n:ℝ)*(0.234*n) := by
    rw [evaluatePair (witness r n) w a b (fun x y => he a x b y h) same]
    simpa using (sum_le_sum (s := univ) fun x _ => witnessCost hn a x b)
  have low : (n:ℝ)*(0.71*n) ≤ ∑ t,w t := by
    have h := evaluatePair (witness r n) w i j (fun x y => he i x j y ij) (fun _ _ => 1)
    simp only [one_mul] at h; rw [h]
    simpa using sum_le_sum (s := univ) (fun x _ => witnessRow hn i x j)
  have pt (t : Word r n) : w t ≤ same (t i) (t j)*w t+same (t i) (t k)*w t+same (t j) (t k)*w t := by
    by_cases a : blue (t i) <;> by_cases b : blue (t j) <;> by_cases c : blue (t k) <;>
      simp [same,a,b,c] <;> linarith [hw t]
  have h := sum_le_sum (s := univ) fun t _ => pt t
  rw [sum_add_distrib,sum_add_distrib] at h
  nlinarith [bound i j ij,bound i k ik,bound j k jk,show (64:ℝ) ≤ n by exact_mod_cast hn]

theorem baseline (hr : 3 ≤ r) (hn : 64 ≤ n) : 0.71 ≤ ratio r n+33/n := by
  by_contra! h
  have hp : 0 < (n:ℝ) := by exact_mod_cast (show 0 < n by omega)
  have he (i : Fin r) (x : Fin n) (j : Fin r) : 0.71 ≤ avg (witness r n) i x j :=
    (le_div_iff₀ hp).mpr (witnessRow hn i x j)
  exact witnessBad hr hn (denseRounding _ hr hn (fun _ _ _ _ _ _ => rfl)
    (fun i x j _ => le_trans (by norm_num) (he i x j)) (fun i x j _ => h.trans_le (he i x j)))

theorem rounding : RoundingBound := by
  intro r n hr hn
  rw [sub_le_iff_le_add,add_comm]
  have h := baseline hr hn
  refine csSup_le (show (values r n).Nonempty from ⟨0,Set.mem_insert _ _⟩) ?_
  rintro x (hz|⟨_,T,ht,hd,hbad⟩)
  · rw [hz]; linarith
  by_contra! hh
  exact hbad (denseRounding T hr hn ht (fun i a j hij => le_trans (by linarith) (hd i a j hij))
    (fun i a j hij => hh.trans_le (hd i a j hij)))

#print axioms witnessBad
#print axioms rounding
end
end
end Multipartite
