import SolitonClassification.SixfoldInflectionCount
import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.Data.Set.Card

noncomputable section
open Set
namespace ClosedSimilarity.SixfoldSector

/-- An even curvature with period twice the half-arc length, and exactly one
interior simple zero on the closed half arc, has two distinct simple zeros per period
on any number of whole periods, counted in one half-open arclength interval. -/
theorem reflected_simple_zeros (q : ℕ) {k : ℝ → ℝ} {T t : ℝ} (ht : t∈Ioo 0 T)
    (even : ∀s,k (-s)=k s) (per : Function.Periodic k (2*T))
    (kt : k t=0) (dt : deriv k t ≠ 0)
    (unique : ∀s∈Icc 0 T,k s=0 → s=t) :
    {s : ℝ | s∈Ico 0 ((q:ℝ)*(2*T)) ∧ k s=0}.ncard=2*q ∧
      ∀s∈Ico 0 ((q:ℝ)*(2*T)),k s=0 → deriv k s≠0 := by
  let P:=2*T
  have hp : 0<P := by dsimp [P];linarith [ht.1,ht.2]
  have shift (i : ℕ) (s : ℝ) : k ((i:ℝ)*P+s)=k s := by
    induction i with
    | zero => simp
    | succ i h =>
      rw [Nat.cast_succ,show ((i:ℝ)+1)*P+s=((i:ℝ)*P+s)+P by ring,per,h]
  have mirror (s : ℝ) : k (P-s)=k s := by
    rw [show P-s=(-s)+P by ring,per,even]
  have ds (i : ℕ) (s : ℝ) : deriv k ((i:ℝ)*P+s)=deriv k s := by
    rw [←deriv_comp_const_add,funext (shift i)]
  have dm (s : ℝ) : deriv k (P-s)= -deriv k s := by
    have a:=congrArg (fun g : ℝ → ℝ => deriv g s) (funext mirror)
    change deriv (fun x => k (P-x)) s=deriv k s at a
    rw [deriv_comp_const_sub] at a
    linarith
  let offset : Bool → ℝ := fun b => if b then P-t else t
  have ho (b : Bool) : offset b∈Ioo 0 P := by
    have small : t<P := by dsimp [P];linarith [ht.1,ht.2]
    cases b
    · exact ⟨ht.1,small⟩
    · exact ⟨sub_pos.mpr small,sub_lt_self _ ht.1⟩
  have oi : Function.Injective offset := by
    intro b c e
    cases b <;> cases c <;> try rfl
    all_goals simp only [offset,Bool.false_eq_true,if_false,if_true] at e
    all_goals dsimp [P] at e;linarith [ht.2]
  let loc (i : Fin q × Bool) : ℝ := ((i.1.val:ℝ)*P)+offset i.2
  have li : Function.Injective loc := by
    rintro ⟨i,b⟩ ⟨j,c⟩ eq
    change (i.val:ℝ)*P+offset b=(j.val:ℝ)*P+offset c at eq
    have ij : i=j := by
      rcases lt_trichotomy i j with lt|same|gt
      · have h : (i.val:ℝ)+1≤(j.val:ℝ) := by exact_mod_cast lt
        nlinarith [mul_le_mul_of_nonneg_right h hp.le,(ho b).2,(ho c).1]
      · exact same
      · have h : (j.val:ℝ)+1≤(i.val:ℝ) := by exact_mod_cast gt
        nlinarith [mul_le_mul_of_nonneg_right h hp.le,(ho c).2,(ho b).1]
    subst j
    exact Prod.ext rfl (oi (by linarith))
  have hits (b : Bool) : k (offset b)=0 ∧ deriv k (offset b)≠0 := by
    cases b
    · exact ⟨kt,dt⟩
    · exact ⟨(mirror t).trans kt,by simpa only [offset,if_true,dm,neg_ne_zero] using dt⟩
  have ranges : {s : ℝ | s∈Ico 0 ((q:ℝ)*(2*T)) ∧ k s=0}=range loc := by
    ext s
    constructor
    · rintro ⟨hs,zero⟩
      let i:=⌊s/P⌋₊
      have l : (i:ℝ)≤s/P := Nat.floor_le (div_nonneg hs.1 hp.le)
      have h : s/P<(i:ℝ)+1 := Nat.lt_floor_add_one _
      have l' := (le_div_iff₀ hp).mp l
      have h' := (div_lt_iff₀ hp).mp h
      have ni : i<q := by
        have a : (i:ℝ)<(q:ℝ) := by
          apply lt_of_not_ge
          intro bad
          have := mul_le_mul_of_nonneg_right bad hp.le
          dsimp [P] at l' this
          nlinarith [hs.2]
        exact_mod_cast a
      let v:=s-(i:ℝ)*P
      have lv : 0≤v := by dsimp [v];linarith
      have hv : v<P := by dsimp [v];nlinarith
      have E : (i:ℝ)*P+v=s := by dsimp [v];ring
      have z : k v=0 := by rw [←shift i v,E,zero]
      by_cases left : v≤T
      · have vt:=unique v ⟨lv,left⟩ z
        exact ⟨(⟨i,ni⟩,false),by simpa only [loc,offset,Bool.false_eq_true,if_false,←vt] using E⟩
      · have other : P-v∈Icc 0 T := by constructor <;> dsimp [P] at * <;> linarith
        have vt:=unique (P-v) other ((mirror v).trans z)
        exact ⟨(⟨i,ni⟩,true),by change (i:ℝ)*P+(P-t)=s;linarith⟩
    · rintro ⟨⟨i,b⟩,rfl⟩
      have ni : (i.val:ℝ)+1≤(q:ℝ) := by exact_mod_cast i.isLt
      have lower : 0≤(i.val:ℝ)*P := by positivity
      have upper:=mul_le_mul_of_nonneg_right ni hp.le
      refine ⟨⟨?_,?_⟩,?_⟩
      · dsimp only [loc];linarith [(ho b).1]
      · dsimp only [loc];dsimp [P] at upper ⊢;dsimp [P] at hp
        have := (ho b).2
        dsimp [P] at this
        nlinarith
      · exact (shift i.val (offset b)).trans (hits b).1
  constructor
  · rw [ranges,Set.ncard_range_of_injective li,Nat.card_eq_fintype_card]
    simp [Nat.mul_comm]
  · intro s hs kz
    have m : s∈range loc := ranges ▸ (show s∈{x : ℝ | x∈Ico 0 ((q:ℝ)*(2*T)) ∧ k x=0} from ⟨hs,kz⟩)
    obtain ⟨⟨i,b⟩,rfl⟩:=m
    rw [show loc (i,b)=(i.val:ℝ)*P+offset b by rfl,ds]
    exact (hits b).2

end ClosedSimilarity.SixfoldSector
#print axioms ClosedSimilarity.SixfoldSector.reflected_simple_zeros
