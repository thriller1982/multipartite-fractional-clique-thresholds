module
public import Gap
namespace Multipartite
open Finset Filter Classical
@[expose] public section
noncomputable section
variable {r n m : ℕ}

theorem complete_decomp (G : Graph r n) (hn : 0 < n) (hf : FloorDeg G n) : Decomposes G := by
  have full (i x j y) (h : i ≠ j) : G.adj i x j y = true := by
    by_contra hh
    let f := fun z => if G.adj i x j z then (1:ℕ) else 0
    have ht : ∑ z,f z < ∑ _z : Fin n,(1:ℕ) := by
      apply sum_lt_sum (fun z _ => by unfold f; split <;> omega)
      exact ⟨y,mem_univ _,by simp [f,hh]⟩
    have h1 := hf i x j h
    change n ≤ ∑ z,f z at h1
    simp only [sum_const,card_univ,Fintype.card_fin,smul_eq_mul,mul_one] at ht
    omega
  let _ : Nonempty (Word r n) := ⟨fun _ => ⟨0,hn⟩⟩
  let N := (Fintype.card (Word r n) : ℝ)
  have hp : 0 < N := by unfold N; exact_mod_cast (Fintype.card_pos : 0 < Fintype.card (Word r n))
  let w := (n:ℝ)*n/N
  refine ⟨fun _ => w,fun _ => div_nonneg (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) hp.le,
    fun _ _ i j hij => full i _ j _ hij,?_⟩
  intro i x j y h
  have hij : i ≠ j := by rintro rfl; rw [G.within] at h; contradiction
  let L := fun a b : Fin n => ∑ t : Word r n, if t i = a ∧ t j = b then w else 0
  have eq (a b : Fin n) : L a b = L x y := by
    let e : Word r n ≃ Word r n := Equiv.piCongrRight (fun k : Fin r =>
      if k = i then Equiv.swap x a else Equiv.swap y b)
    unfold L
    rw [← Equiv.sum_comp e]
    apply sum_congr rfl
    intro t _
    have hi : e t i = a ↔ t i = x := by
      change (if i = i then Equiv.swap x a else Equiv.swap y b) (t i) = a ↔ _
      rw [ite_eq_left rfl,← Equiv.eq_symm_apply]; simp
    have hj : e t j = b ↔ t j = y := by
      change (if j = i then Equiv.swap x a else Equiv.swap y b) (t j) = b ↔ _
      rw [ite_eq_right hij.symm,← Equiv.eq_symm_apply]; simp
    simp only [hi,hj]
  have total : ∑ a,∑ b,L a b = N*w := by
    unfold L
    simp_rw [sum_comm (s := (univ : Finset (Fin n))) (t := (univ : Finset (Word r n)))]
    simp [ite_and,N]
  simp_rw [eq] at total
  simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at total
  change L x y = 1
  have hp' : 0 < (n:ℝ) := by exact_mod_cast hn
  unfold w at total
  rw [mul_div_cancel₀ _ hp.ne'] at total
  exact mul_left_cancel₀ hp'.ne' (mul_left_cancel₀ hp'.ne' (by rw [total,mul_one]))

theorem A_strict (r : ℕ) (hn : 0 < n) : A r n < n := by
  rcases A_cases r n with hz|⟨_,G,_,hf,hd⟩
  · omega
  by_contra! he
  exact hd (complete_decomp G hn (fun i x j h => he.trans (hf i x j h)))

def colors (r n : ℕ) : Graph r n where
  adj i x j y := decide (i ≠ j ∧ x ≠ y)
  symm i x j y := by simp [ne_comm]
  within i x y := by simp

theorem colorDegree (i : Fin r) (x : Fin n) (j : Fin r) (h : i ≠ j) :
    deg (colors r n) i x j = n-1 := by
  simp only [deg,colors,decide_eq_true_eq,and_iff_right h]
  rw [← sum_filter]
  have he : (univ.filter (fun y => x ≠ y)) = univ.erase x := by ext; simp [ne_comm]
  rw [he,sum_const,card_erase_of_mem (mem_univ _),card_univ,Fintype.card_fin,smul_eq_mul,mul_one]

theorem largeParts (hm : 2 ≤ m) (hr : m < r) : A r m = m-1 := by
  refine le_antisymm (by have := A_strict r (show 0 < m by omega); omega) ?_
  refine le_A (by omega) ⟨colors r m,fun i x j k a b => (colorDegree i x j a).trans
    (colorDegree i x k b).symm,fun i x j a => (colorDegree i x j a).ge,?_⟩
  rintro ⟨w,_,hc,he⟩
  have hz (t : Word r m) : w t = 0 := by
    by_contra ht
    have hi : Function.Injective t := by
      intro i j h; by_contra hn
      have hk := hc t ht i j hn
      simp [colors,h] at hk
    have h := Fintype.card_le_of_injective t hi
    simp at h; omega
  have h := he ⟨0,by omega⟩ ⟨0,by omega⟩ ⟨1,by omega⟩ ⟨1,by omega⟩ (by simp [colors,Fin.ext_iff])
  simp [hz] at h

#print axioms largeParts


theorem largeRatio (hm : 2 ≤ m) (hr : m < r) :
    ratio r m = 1-1/(m:ℝ) := by
  have hp : 0 < (m:ℝ) := by exact_mod_cast (show 0 < m by omega)
  unfold ratio; rw [largeParts hm hr,Nat.cast_sub (by omega),Nat.cast_one,sub_div,div_self hp.ne']

theorem tailUpper (hm : 2 ≤ m) (hr : m < r) : gap r m ≤ 1/(m:ℝ) := by
  unfold gap; rw [largeRatio hm hr]
  linarith [threshold_one (show 3 ≤ r by omega)]

theorem tailLower (hm : 2 ≤ m) {b : ℝ} (hb : ∀ r, m < r → gap r m ≤ b) :
    1/(m:ℝ) ≤ b := by
  by_contra! hh
  let ε := 1/(m:ℝ)-b
  have he : 0 < ε := sub_pos.mpr hh
  obtain ⟨k,hk⟩ := exists_nat_gt (1/ε)
  let n := k+m
  have hn : 2 ≤ n := by unfold n; omega
  have hn' : 0 < (n:ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hsmall : 1/(n:ℝ) < ε := by
    rw [div_lt_iff₀' hn']
    have hnk : (k:ℝ) ≤ n := by exact_mod_cast (show k ≤ n by unfold n;omega)
    exact (div_lt_iff₀ he).mp (hk.trans_le hnk)
  have hmn : m < n+1 := by unfold n; omega
  have hi := ratio_le (show 3 ≤ n+1 by omega) n
  rw [largeRatio hn (Nat.lt_succ_self n)] at hi
  have hu := hb _ hmn
  unfold gap at hu
  rw [largeRatio hm hmn] at hu
  unfold ε at hsmall
  linarith

theorem tailSupremum (hm : 2 ≤ m) :
    sSup {x | ∃ r, m < r ∧ x = gap r m} = 1/(m:ℝ) := by
  have hb : BddAbove {x | ∃ r, m < r ∧ x = gap r m} := by
    refine ⟨1/(m:ℝ),?_⟩
    rintro _ ⟨r,hr,rfl⟩; exact tailUpper hm hr
  apply le_antisymm
  · refine csSup_le ⟨gap (m+1) m,m+1,Nat.lt_succ_self m,rfl⟩ ?_
    rintro _ ⟨r,hr,rfl⟩; exact tailUpper hm hr
  · exact tailLower hm fun r hr => le_csSup hb ⟨r,hr,rfl⟩

theorem errorLower (hm : 2 ≤ m) : 1/(m:ℝ) ≤ E m :=
  tailLower hm fun r hr => gap_le (by omega) m

theorem uniformUpper (hm : 2 ≤ m) (c : ℝ) (hc : 1/(m:ℝ) ≤ c)
    (h : ∀ r,3 ≤ r → r ≤ m → gap r m ≤ c) : E m ≤ c := by
  refine E_le fun r hr => ?_
  rcases le_or_gt r m with hl|hl
  · exact h r hr hl
  · exact (tailUpper hm hl).trans hc

#print axioms tailSupremum
#print axioms errorLower
end
end
end Multipartite
