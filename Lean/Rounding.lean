module
public import Network
public import Tail
namespace Multipartite
open Finset Filter Classical
@[expose] public section
noncomputable section
variable {r n m : ℕ}

open Correction

abbrev PairIndex (r : ℕ) := {p : Fin r × Fin r // p.1 < p.2}
def matrixOf (T : Table r n) (p : PairIndex r) : Mat n :=
  fun i j => T.val p.val.1 i p.val.2 j
def scale (n : ℕ) : ℝ := 1-32/n
def diff (s l : Vertex r n → ℝ) (i : Fin r) : Vector n := fun a => l (i,a)-s (i,a)
def repaired (T : Table r n) (s l : Vertex r n → ℝ) : Network r n :=
  fun a => scale n*induce T a + fixMatrix (matrixOf T a.1)
    (diff s l a.1.val.1) (diff s l a.1.val.2) a.2.1 a.2.2

theorem linFix (B : Mat n) (e f g k : Vector n) (a b : ℝ) :
    fixMatrix B (fun i => a*e i+b*g i) (fun i => a*f i+b*k i) =
      fun i j => a*fixMatrix B e f i j+b*fixMatrix B g k i j := by
  have hs := linearity B g k (fun _ => 0) (fun _ => 0) b
  have hz : fixMatrix B (fun _ => 0) (fun _ => 0) = fun _ _ => 0 := by
    funext i j; simp [fixMatrix,initial,flow,Correction.residual,col]
  simp only [add_zero,hz] at hs
  rw [linearity,hs]

theorem stableRepair (T : Table r n) (s : Vertex r n → ℝ) :
    StableMix (fun l => HasWeights (repaired T s l)) := by
  intro l k hl hk a b ha hb hab
  have he (i : Fin r) : diff s (fun j => a*l j+b*k j) i =
      fun j => a*diff s l i j+b*diff s k i j := by
    funext j; unfold diff; linarith [congrArg (fun t => t*s (i,j)) hab]
  have eq : repaired T s (fun j => a*l j+b*k j) =
      fun z => a*repaired T s l z+b*repaired T s k z := by
    funext z; unfold repaired
    rw [he,he,linFix]
    linarith [congrArg (fun t => t*(scale n*induce T z)) hab]
  rw [eq]; exact mixWeights _ _ hl hk _ _ ha hb hab

theorem denseRounding (T : Table r n) (hr : 3 ≤ r) (hn : 64 ≤ n)
    (ht : Regular T) (hd : ∀ i x j,i ≠ j → 2/3 ≤ avg T i x j)
    (ha : ∀ i x j,i ≠ j → ratio r n+33/n < avg T i x j) : Representable T := by
  have hn' : 0 < n := by omega
  have np : 0 < (n:ℝ) := by exact_mod_cast hn'
  have n64 : (64:ℝ) ≤ n := by exact_mod_cast hn
  have hs0 : 0 < scale n := by unfold scale; rw [sub_pos,div_lt_one np]; linarith
  have chooseJ : ∀ i : Fin r,∃ j : Fin r,i ≠ j := by
    intro i; by_cases h : i.val = 0
    · exact ⟨⟨1,by omega⟩,by simp [Fin.ext_iff,h]⟩
    · exact ⟨⟨0,by omega⟩,by simp [Fin.ext_iff,h]⟩
  choose other ho using chooseJ
  let d := fun v : Vertex r n => ∑ y,T.val v.1 v.2 (other v.1) y
  let s := fun v => scale n*d v
  have deq (i : Fin r) (x : Fin n) (j : Fin r) (hij : i ≠ j) :
      d (i,x) = ∑ y,T.val i x j y := by
    exact (div_left_inj₀ np.ne').mp (ht i x (other i) j (ho i) hij)
  have dd (i : Fin r) (x : Fin n) : 2*(n:ℝ)/3 ≤ d (i,x) := by
    have hh := (le_div_iff₀ np).mp (hd i x (other i) (ho i))
    change _ ≤ ∑ y,T.val i x (other i) y
    linarith
  have sh (i : Fin r) (x : Fin n) : (A r n : ℝ)+1 < s (i,x) := by
    have hu : d (i,x) ≤ n := by
      have hh := sum_le_sum (s := univ) fun y _ => (T.bounds i x (other i) y).2
      simpa [d] using hh
    have h1 := (lt_div_iff₀ np).mp (ha i x (other i) (ho i))
    unfold ratio at h1
    rw [add_mul,div_mul_cancel₀ _ np.ne',div_mul_cancel₀ _ np.ne'] at h1
    change (A r n : ℝ)+33 < d (i,x) at h1
    have hs : 0 ≤ 32/(n:ℝ) := div_nonneg (by norm_num) np.le
    unfold s scale; nlinarith [mul_le_mul_of_nonneg_left hu hs,div_mul_cancel₀ (32:ℝ) np.ne']
  have he : EqualTotals s := by
    intro i j; by_cases hij : i = j
    · subst j; rfl
    unfold s
    simp_rw [deq i _ j hij,deq j _ i (Ne.symm hij),← mul_sum]
    rw [sum_comm]; simp_rw [T.symm i _ j]
  have rows (p : PairIndex r) (x : Fin n) : row (matrixOf T p) x = d (p.val.1,x) :=
    (deq _ _ _ p.property.ne).symm
  have cols (p : PairIndex r) (y : Fin n) : col (matrixOf T p) y = d (p.val.2,y) := by
    rw [deq _ _ _ p.property.ne.symm]; unfold col matrixOf
    simp_rw [T.symm p.val.1 _ p.val.2]
  have dense (p : PairIndex r) : Dense (matrixOf T p) :=
    ⟨fun x y => T.bounds _ _ _ _,fun x => (dd _ _).trans_eq (rows p x).symm,
      fun y => (dd _ _).trans_eq (cols p y).symm⟩
  have rep : HasWeights (repaired T s s) := by
    apply roundTotals s he _ (stableRepair T s)
    intro l hl hw ht'
    have hfix (p : PairIndex r) := repair (dense p) hn'
      (e := diff s l p.val.1) (f := diff s l p.val.2) (h := 1)
      (by unfold diff;rw [sum_sub_distrib,sum_sub_distrib,hl _ p.val.2,he _ p.val.2])
      (fun i => ht' _) (fun j => ht' _)
    apply networkRounding (d := l) _ _ hw _ (A_strict r hn')
    · rintro ⟨p,x,y⟩
      obtain ⟨lo,up⟩ := abs_le.mp ((hfix p).2.2 x y)
      have h1 : 17*1/(n:ℝ) ≤ scale n := by
        unfold scale; field_simp; linarith
      have h2 : scale n+17*1/(n:ℝ) ≤ 1 := by unfold scale; field_simp; linarith
      have h0 : 0 ≤ matrixOf T p x y := (dense p).entry x y |>.1
      have h3 : matrixOf T p x y ≤ 1 := ((dense p).entry x y).2
      change 0 ≤ scale n*matrixOf T p x y+_ ∧ scale n*matrixOf T p x y+_ ≤ 1
      constructor <;> linarith [mul_le_mul_of_nonneg_right h1 h0,mul_le_mul_of_nonneg_right h2 h0]
    · constructor
      · rintro ⟨p,x⟩; rw [sliceLeft]
        have h1 := congrFun (hfix p).1 x
        unfold row at h1
        simp only [repaired,induce,sum_add_distrib,← mul_sum,h1,diff]
        rw [← show row (matrixOf T p) x = ∑ y,T.val p.val.1 x p.val.2 y from rfl,rows]
        unfold s; ring
      · rintro ⟨p,y⟩; rw [sliceRight]
        have h1 := congrFun (hfix p).2.1 y
        unfold col at h1
        simp only [repaired,induce,sum_add_distrib,← mul_sum,h1,diff]
        rw [← show col (matrixOf T p) y = ∑ x,T.val p.val.1 x p.val.2 y from rfl,cols]
        unfold s; ring
    · rintro ⟨i,x⟩; linarith [sh i x,(abs_le.mp (ht' (i,x))).1]
  obtain ⟨w,hw,hwe⟩ := rep
  apply (weights_iff T).mp
  refine ⟨fun t => w t*(scale n)⁻¹,fun t => mul_nonneg (hw t) (inv_nonneg.mpr hs0.le),?_⟩
  intro z
  have aux (p : Prop) [Decidable p] (a b : ℝ) : (if p then a*b else 0) = (if p then a else 0)*b := by
    split <;> simp
  simp_rw [aux,← sum_mul,hwe]
  simp [repaired,diff,fixMatrix,initial,flow,Correction.residual,col]
  field_simp

#print axioms denseRounding
end
end
end Multipartite
