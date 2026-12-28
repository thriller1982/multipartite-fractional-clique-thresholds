module
public import Repair
public import Mathlib.LinearAlgebra.Dimension.Constructions
namespace Multipartite
open Finset Filter Classical
@[expose] public section
noncomputable section
variable {r n m : ℕ}

variable {ι : Type} [Fintype ι]

def Boxed (x : ι → ℝ) := ∀ i,0 ≤ x i ∧ x i ≤ 1
def interiorSet (x : ι → ℝ) := univ.filter fun i => 0 < x i ∧ x i < 1
def Direction (x v : ι → ℝ) :=
  (∃ i,v i ≠ 0) ∧ ∀ i,v i ≠ 0 → 0 < x i ∧ x i < 1
def move (x v : ι → ℝ) (a : ℝ) (i : ι) := x i + a*v i

theorem endpoint {x v : ι → ℝ} (h : Boxed x) (d : Direction x v) :
    ∃ a : ℝ,0 < a ∧ Boxed (move x v a) ∧ (interiorSet (move x v a)).card < (interiorSet x).card := by
  let S := univ.filter fun i => v i ≠ 0
  obtain ⟨i,hi⟩ := d.1
  let t := fun j => if v j > 0 then (1-x j)/v j else -x j/v j
  obtain ⟨k,hk,hmin⟩ := exists_min_image S t ⟨i,mem_filter.mpr ⟨mem_univ _,hi⟩⟩
  have hne := (mem_filter.mp hk).2
  obtain ⟨h1,h2⟩ := d.2 k hne
  have hp : 0 < t k := by
    unfold t; split
    next hpos => exact div_pos (by linarith) hpos
    next hneg => exact div_pos_of_neg_of_neg (by linarith) (lt_of_le_of_ne (le_of_not_gt hneg) hne)
  refine ⟨t k,hp,?_,card_lt_card ?_⟩
  · intro j
    unfold move
    by_cases hj : v j = 0
    · simpa [hj] using h j
    have ht := hmin j (mem_filter.mpr ⟨mem_univ _,hj⟩)
    obtain ⟨lo,up⟩ := h j
    rcases lt_or_gt_of_ne hj with hv|hv
    · rw [show t j = -x j/v j by simp [t,not_lt_of_ge hv.le],le_div_iff_of_neg hv] at ht
      constructor <;> nlinarith
    · rw [show t j = (1-x j)/v j by simp [t,hv],le_div_iff₀ hv] at ht
      constructor <;> nlinarith
  · constructor
    · intro j hj
      by_cases hv : v j = 0
      · exact mem_filter.mpr ⟨mem_univ _,by simpa [move,hv] using (mem_filter.mp hj).2⟩
      exact mem_filter.mpr ⟨mem_univ _,d.2 j hv⟩
    · intro hs
      have ht := (mem_filter.mp (hs (mem_filter.mpr ⟨mem_univ k,h1,h2⟩))).2
      unfold move t at ht
      split at ht <;> rw [div_mul_cancel₀ _ hne] at ht <;> linarith

def StableMix (P : (ι → ℝ) → Prop) :=
  ∀ x y : ι → ℝ,P x → P y → ∀ a b : ℝ,0 ≤ a → 0 ≤ b → a+b = 1 →
    P (fun i => a*x i+b*y i)

theorem roundBox (F P : (ι → ℝ) → Prop) (mix : StableMix P)
    (step : ∀ x,Boxed x → F x → ¬ P x → ∃ v,Direction x v ∧
      ∀ a : ℝ,Boxed (move x v a) → F (move x v a))
    (x : ι → ℝ) (hx : Boxed x) (hf : F x) : P x := by
  suffices H : ∀ k : ℕ,∀ z,Boxed z → F z → (interiorSet z).card ≤ k → P z from H _ x hx hf le_rfl
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro z hz hF hk
    by_contra hp
    obtain ⟨v,hv,hline⟩ := step z hz hF hp
    obtain ⟨a,ha,hza,hca⟩ := endpoint hz hv
    have hneg : Direction z (fun i => -v i) := by simpa [Direction] using hv
    obtain ⟨b,hb,hzb,hcb⟩ := endpoint hz hneg
    have eq : move z (fun i => -v i) b = move z v (-b) := by funext i; simp [move]
    rw [eq] at hzb hcb
    have pa := ih _ (hca.trans_le hk) _ hza (hline a hza) le_rfl
    have pb := ih _ (hcb.trans_le hk) _ hzb (hline (-b) hzb) le_rfl
    have hab := add_pos ha hb
    have pm := mix _ _ pa pb (b/(a+b)) (a/(a+b)) (div_pos hb hab).le
      (div_pos ha hab).le (by field_simp; ring)
    apply hp
    convert pm using 1
    funext i; unfold move; field_simp; ring

#print axioms roundBox

def Whole (x : ℝ) := ∃ a : ℤ,x = a

omit [Fintype ι] in
theorem whole_sum {f : ι → ℝ} (S : Finset ι) (hf : ∀ i ∈ S,Whole (f i)) :
    Whole (∑ i ∈ S,f i) := by
  induction S using Finset.induction_on with
  | empty => exact ⟨0,by simp⟩
  | @insert i S hi ih =>
    obtain ⟨a,ha⟩ := hf i (mem_insert_self _ _)
    obtain ⟨b,hb⟩ := ih fun j hj => hf j (mem_insert_of_mem hj)
    exact ⟨a+b,by rw [sum_insert hi,ha,hb,Int.cast_add]⟩

theorem twoFractional {x : ι → ℝ} (hx : Boxed x) (S : Finset ι) (hs : Whole (∑ i ∈ S,x i))
    (i : ι) (hi : i ∈ S) (hf : i ∈ interiorSet x) :
    ∃ j ∈ S,j ≠ i ∧ j ∈ interiorSet x := by
  by_contra! h
  have ht : Whole (∑ j ∈ S.erase i,x j) := by
    apply whole_sum
    intro j hj
    obtain ⟨h1,h2⟩ := mem_erase.mp hj
    have hh := h j h2 h1
    have hn : ¬ (0 < x j ∧ x j < 1) := fun hn => hh (mem_filter.mpr ⟨mem_univ _,hn⟩)
    obtain ⟨a,b⟩ := hx j
    rcases a.eq_or_lt with h0|h0
    · exact ⟨0,by simp [← h0]⟩
    · exact ⟨1,by rw [Int.cast_one]; exact le_antisymm b (not_lt.mp fun k => hn ⟨h0,k⟩)⟩
  obtain ⟨a,ha⟩ := hs
  obtain ⟨b,hb⟩ := ht
  have he : x i = ((a-b : ℤ) : ℝ) := by
    rw [Int.cast_sub,← ha,← hb,← sum_erase_add _ _ hi]; ring
  have hh := (mem_filter.mp hf).2
  rw [he] at hh
  have hk : 0 < a-b ∧ a-b < 1 := by exact_mod_cast hh
  omega

variable {κ : Type} [Fintype κ] [DecidableEq κ]

def slice (p : ι → κ) (x : ι → ℝ) (i : κ) := ∑ j ∈ univ.filter (fun j => p j = i),x j

theorem sliceSum (p : ι → κ) (x : ι → ℝ) : ∑ i,slice p x i = ∑ j,x j := by
  unfold slice; simp_rw [sum_filter]; rw [sum_comm]; simp

omit [Fintype κ] in
theorem activeCard (p : ι → κ) (x : ι → ℝ) (hx : Boxed x) (hi : ∀ i,Whole (slice p x i)) :
    2*((interiorSet x).image p).card ≤ (interiorSet x).card := by
  let S := interiorSet x
  let U := S.image p
  have h1 (i : κ) (h : i ∈ U) : 2 ≤ (S.filter fun a => p a = i).card := by
    obtain ⟨j,hj,rfl⟩ := mem_image.mp h
    obtain ⟨k,hk,hn,hk'⟩ := twoFractional hx _ (hi (p j)) j (by simp) hj
    by_contra! hlt
    exact hn (card_le_one.mp (show (S.filter fun a => p a = p j).card ≤ 1 by omega)
      k (mem_filter.mpr ⟨hk',(mem_filter.mp hk).2⟩) j (mem_filter.mpr ⟨hj,rfl⟩))
  have h2 := sum_le_sum (s := U) h1
  rw [sum_const,smul_eq_mul,mul_comm] at h2
  refine h2.trans ?_
  simp_rw [card_filter]; rw [sum_comm]
  have hh (j : ι) (hj : j ∈ S) : (∑ i ∈ U, if p j = i then 1 else 0 : ℕ) = 1 := by
    simp [show p j ∈ U from mem_image_of_mem _ hj]
  exact le_of_eq ((sum_congr rfl hh).trans (by simp [S]))

def supported (S : Finset ι) (f : S → ℝ) (a : ι) :=
  if h : a ∈ S then f ⟨a,h⟩ else 0

theorem directionOfRank (x : ι → ℝ) (p q : ι → κ) (hx : Boxed x)
    (hp : ∀ i,Whole (slice p x i)) (hq : ∀ i,Whole (slice q x i))
    (hne : (interiorSet x).Nonempty) :
    ∃ v, Direction x v ∧ (∀ i,slice p v i = 0) ∧ (∀ i,slice q v i = 0) := by
  let S := interiorSet x
  let A := S.image p
  let B := S.image q
  obtain ⟨j,hj⟩ := hne
  have hbj : q j ∈ B := mem_image_of_mem _ hj
  let T := B.erase (q j)
  let F : (S → ℝ) →ₗ[ℝ] ((↥A ⊕ ↥T) → ℝ) :=
    { toFun := fun f => Sum.elim (fun i => slice p (supported S f) i.val)
        (fun i => slice q (supported S f) i.val)
      map_add' := by
        intro f g; funext i
        have h : supported S (f+g) = fun a => supported S f a+supported S g a := by
          funext a; unfold supported; split <;> simp
        cases i <;> simp [h,slice,sum_add_distrib]
      map_smul' := by
        intro c f; funext i
        have h : supported S (c • f) = fun a => c*supported S f a := by
          funext a; unfold supported; split <;> simp
        cases i <;> simp [h,slice,mul_sum] }
  have hn : ¬Function.Injective F := by
    intro hf
    have hc := LinearMap.finrank_le_finrank_of_injective hf
    rw [Module.finrank_pi,Module.finrank_pi,Fintype.card_sum,Fintype.card_coe,Fintype.card_coe,
      Fintype.card_coe,show T.card = B.card-1 from card_erase_of_mem hbj] at hc
    have h1 : 2*A.card ≤ S.card := activeCard p x hx hp
    have h2 : 2*B.card ≤ S.card := activeCard q x hx hq
    have h3 : 0 < B.card := card_pos.mpr ⟨_,hbj⟩
    omega
  unfold Function.Injective at hn
  push Not at hn
  obtain ⟨f,g,hfg,hne'⟩ := hn
  let v := supported S (f-g)
  have hv : F (f-g) = 0 := by rw [map_sub,hfg,sub_self]
  have zero (l : ι → κ) (i : κ) (hi : i ∉ S.image l) : slice l v i = 0 := by
    apply sum_eq_zero
    intro a ha
    have hh : a ∉ S := fun h => hi (mem_image.mpr ⟨a,h,(mem_filter.mp ha).2⟩)
    simp [v,supported,hh]
  have hrow (i : κ) : slice p v i = 0 := by
    by_cases hi : i ∈ A
    · exact congrFun hv (.inl ⟨i,hi⟩)
    · exact zero p i hi
  have hcol (i : κ) (h : i ≠ q j) : slice q v i = 0 := by
    by_cases hi : i ∈ B
    · exact congrFun hv (.inr ⟨i,mem_erase.mpr ⟨h,hi⟩⟩)
    · exact zero q i hi
  refine ⟨v,⟨?_,?_⟩,hrow,?_⟩
  · by_contra! h
    apply hne'; funext a
    exact sub_eq_zero.mp (by simpa [v,supported,a.property] using h a.val)
  · intro a ha
    by_cases hi : a ∈ S
    · exact (mem_filter.mp hi).2
    · simp [v,supported,hi] at ha
  · intro i; by_cases h : i = q j
    · subst i
      rw [← sum_eq_single_of_mem (q j) (mem_univ _) (fun k _ hn => hcol k hn),sliceSum,← sliceSum p]
      simp [hrow]
    · exact hcol i h

def BinaryVector (v : ι → ℝ) := ∀ i,v i = 0 ∨ v i = 1

theorem binaryOrInterior {x : ι → ℝ} (hx : Boxed x) (hn : ¬BinaryVector x) :
    (interiorSet x).Nonempty := by
  unfold BinaryVector at hn; push Not at hn
  obtain ⟨i,hi,hj⟩ := hn
  exact ⟨i,mem_filter.mpr ⟨mem_univ _,lt_of_le_of_ne (hx i).1 (Ne.symm hi),
    lt_of_le_of_ne (hx i).2 hj⟩⟩

theorem binaryRounding (p q : ι → κ) (x : ι → ℝ) (hx : Boxed x)
    (hp : ∀ i,Whole (slice p x i)) (hq : ∀ i,Whole (slice q x i))
    (P : (ι → ℝ) → Prop) (mix : StableMix P)
    (h : ∀ y,BinaryVector y → slice p y = slice p x → slice q y = slice q x → P y) :
    P x := by
  apply roundBox (fun y => slice p y = slice p x ∧ slice q y = slice q x) P mix _ x hx ⟨rfl,rfl⟩
  intro y hy hf hn
  have hn' := binaryOrInterior hy (fun hb => hn (h y hb hf.1 hf.2))
  obtain ⟨v,hv,h1,h2⟩ := directionOfRank y p q hy (by rw [hf.1];exact hp)
    (by rw [hf.2];exact hq) hn'
  refine ⟨v,hv,fun a _ => ?_⟩
  have hh (l : ι → κ) (hl : ∀ i,slice l v i = 0) : slice l (move y v a) = slice l y := by
    funext i
    unfold slice move; rw [sum_add_distrib,← mul_sum]
    change _+a*slice l v i = _
    rw [hl,mul_zero,add_zero]
  exact ⟨(hh _ h1).trans hf.1,(hh _ h2).trans hf.2⟩

#print axioms binaryRounding
#print axioms directionOfRank
end
end
end Multipartite
