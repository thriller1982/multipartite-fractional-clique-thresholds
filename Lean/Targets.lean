module
public import Splitting
namespace Multipartite
open Finset Filter Classical
@[expose] public section
noncomputable section
variable {r n m : ℕ}

abbrev Vertex (r n : ℕ) := Fin r × Fin n

def EqualTotals (x : Vertex r n → ℝ) :=
  ∀ i j : Fin r,(∑ a : Fin n,x (i,a)) = ∑ a : Fin n,x (j,a)

theorem totalsAdd {x y : Vertex r n → ℝ} (hx : EqualTotals x) (hy : EqualTotals y) (a : ℝ) :
    EqualTotals (move x y a) := by
  intro i j
  simp only [move,sum_add_distrib,← mul_sum,hx i j,hy i j]

theorem totalsDirection (b : Vertex r n → ℤ) (x : Vertex r n → ℝ)
    (hx : Boxed x) (he : EqualTotals (fun i => (b i : ℝ)+x i)) (hn : ¬ BinaryVector x) :
    ∃ v,Direction x v ∧ EqualTotals v := by
  obtain ⟨⟨i,a⟩,ha⟩ := binaryOrInterior hx hn
  by_cases h : ∃ j : Fin r,∃ u w : Fin n,u ≠ w ∧ (j,u) ∈ interiorSet x ∧ (j,w) ∈ interiorSet x
  · obtain ⟨j,u,w,huw,hu,hw⟩ := h
    let v := fun z : Vertex r n => (if z = (j,u) then (1:ℝ) else 0)-(if z = (j,w) then 1 else 0)
    refine ⟨v,⟨⟨(j,u),by simp [v,huw]⟩,?_⟩,?_⟩
    · intro z hz
      by_cases h1 : z = (j,u)
      · subst z; exact (mem_filter.mp hu).2
      by_cases h2 : z = (j,w)
      · subst z; exact (mem_filter.mp hw).2
      simp [v,h1,h2] at hz
    · have hv (k : Fin r) : ∑ l : Fin n,v (k,l) = 0 := by
        by_cases hk : k = j <;> simp [v,hk,sum_sub_distrib]
      exact fun k l => (hv k).trans (hv l).symm
  have hall (j : Fin r) : ∃ u : Fin n,(j,u) ∈ interiorSet x := by
    by_contra! hj
    have hz (u : Fin n) : Whole (x (j,u)) := by
      obtain ⟨l,t⟩ := hx (j,u)
      rcases l.eq_or_lt with h0|h0
      · exact ⟨0,by simp [← h0]⟩
      exact ⟨1,by rw [Int.cast_one]; exact le_antisymm t (not_lt.mp fun hh =>
        hj u (mem_filter.mpr ⟨mem_univ _,h0,hh⟩))⟩
    obtain ⟨z,hz'⟩ := whole_sum (f := fun u => x (j,u)) univ (fun u _ => hz u)
    have hh := he i j
    rw [sum_add_distrib,sum_add_distrib,hz'] at hh
    have hsum : Whole (∑ u,x (i,u)) := by
      refine ⟨(∑ u,b (j,u))+z-(∑ u,b (i,u)),?_⟩
      rw [Int.cast_sub,Int.cast_add,Int.cast_sum,Int.cast_sum]; linarith
    have hx' : Boxed (fun u => x (i,u)) := fun u => hx (i,u)
    obtain ⟨k,_,hk,hk'⟩ := twoFractional hx' univ hsum a (mem_univ _)
      (mem_filter.mpr ⟨mem_univ _,(mem_filter.mp ha).2⟩)
    exact h ⟨i,k,a,hk,mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hk').2⟩,ha⟩
  choose u hu using hall
  let v := fun z : Vertex r n => if z.2 = u z.1 then (1:ℝ) else 0
  refine ⟨v,⟨⟨(i,u i),by simp [v]⟩,?_⟩,?_⟩
  · rintro ⟨j,k⟩ hk
    by_cases hh : k = u j
    · subst k; exact (mem_filter.mp (hu j)).2
    simp [v,hh] at hk
  · intro j k; simp [v]

theorem roundTotals (s : Vertex r n → ℝ) (he : EqualTotals s)
    (P : (Vertex r n → ℝ) → Prop) (mix : StableMix P)
    (h : ∀ l,EqualTotals l → (∀ i,Whole (l i)) → (∀ i,|l i-s i| ≤ 1) → P l) : P s := by
  let b := fun i => ⌊s i⌋
  let x := fun i => s i-(b i : ℝ)
  let L := fun (y : Vertex r n → ℝ) i => (b i:ℝ)+y i
  have hx : Boxed x := by
    intro i; unfold x b
    constructor <;> linarith [Int.floor_le (s i),Int.lt_floor_add_one (s i)]
  have eq : L x = s := by funext i; unfold L x; ring
  have mix' : StableMix (fun y => P (L y)) := by
    intro y z hy hz a c ha hc hac
    have hh : L (fun i => a*y i+c*z i) = fun i => a*L y i+c*L z i := by
      funext i; unfold L; linarith [congrArg (fun t => t*(b i:ℝ)) hac]
    rw [hh]; exact mix _ _ hy hz _ _ ha hc hac
  rw [← eq]
  apply roundBox (fun y => EqualTotals (L y)) _ mix' _ x hx (by rw [eq]; exact he)
  intro y hy hf hn
  have hbad : ¬BinaryVector y := by
    intro hb
    apply hn
    apply h _ hf
    · intro i; rcases hb i with hi|hi
      · exact ⟨b i,by simp [L,hi]⟩
      · exact ⟨b i+1,by simp [L,hi]⟩
    · intro i
      have hi := hx i; unfold x at hi
      unfold L; exact abs_le.mpr ⟨by linarith [hy i],by linarith [hy i]⟩
  obtain ⟨v,hv,ht⟩ := totalsDirection b y hy hf hbad
  refine ⟨v,hv,fun a _ => ?_⟩
  have h1 : L (move y v a) = move (L y) v a := by funext i; unfold L move; ring
  rw [h1]; exact totalsAdd hf ht a

#print axioms roundTotals
end
end
end Multipartite
