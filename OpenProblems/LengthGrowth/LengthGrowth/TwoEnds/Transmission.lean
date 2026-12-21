import LengthGrowth.TwoEnds.ProfileSolvers

/-! # The unrestricted H4 transmission domain in outward coordinates -/

noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff ComplexConjugate
namespace LengthGrowth.TwoEnds
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency false
open LengthGrowth.RotatingFront
open LengthGrowth.RotatingFront.Rows

open Edge
variable {x y : Jet} {a : Profile} {K : E →L[ℂ] H} {J : D →L[ℂ] H}

/-- The two inputs are measured with distance increasing away from the origin. -/
structure Transmits (x y : Jet) : Prop where
  pos : Compatible x
  neg : Compatible y
  value : boundary x 0 = boundary y 0
  slope : boundary x 1 = -boundary y 1
  second : boundary x 2 = boundary y 2
  third : boundary x 3 = -boundary y 3

theorem compat_add (hx : Compatible x) (hy : Compatible y) : Compatible (x+y) := by
  intro i
  filter_upwards [half_pos,hx i,hy i,Lp.coeFn_add (x i.castSucc) (y i.castSucc)]
    with s hs a b e
  simp only [Pi.add_apply,rep_add _ _ _ _ s hs.le,a,b,e]

theorem compat_mul (hx : Compatible x) (c : ℂ) : Compatible (c • x) := by
  intro i
  filter_upwards [half_pos,hx i,Lp.coeFn_smul c (x i.castSucc)] with s hs a e
  simp only [Pi.smul_apply,rep_smul c _ _ s hs.le,a,e,smul_eq_mul]

theorem compat_sub (hx : Compatible x) (hy : Compatible y) : Compatible (x-y) := by
  simpa only [neg_one_smul,sub_eq_add_neg] using compat_add hx (compat_mul hy (-1))

theorem tag_add (x y : Jet) (i : Fin 4) :
    boundary (x+y) i = boundary x i + boundary y i :=
  rep_add _ _ _ _ 0 le_rfl

theorem tag_mul (x : Jet) (c : ℂ) (i : Fin 4) :
    boundary (c • x) i = c * boundary x i :=
  rep_smul c _ _ 0 le_rfl

theorem tag_sub (x y : Jet) (i : Fin 4) :
    boundary (x-y) i = boundary x i - boundary y i := by
  rw [sub_eq_add_neg,← neg_one_smul ℂ y,tag_add,tag_mul]
  ring

theorem sector_matching (e : E) (o : D) : Transmits (e.val+o.val) (e.val-o.val) := by
  refine ⟨compat_add e.property.1 o.property.1,compat_sub e.property.1 o.property.1,?_,?_,?_,?_⟩
  all_goals simp only [tag_add,tag_sub,o.property.2.1,o.property.2.2,
    e.property.2.1,e.property.2.2,add_zero,sub_zero,zero_add,zero_sub,neg_neg]

def Transmits.even (t : Transmits x y) : E :=
  ⟨(2:ℂ)⁻¹ • (x+y),compat_mul (compat_add t.pos t.neg) _,
    by rw [tag_mul,tag_add,t.slope,neg_add_cancel,mul_zero],
    by rw [tag_mul,tag_add,t.third,neg_add_cancel,mul_zero]⟩

def Transmits.odd (t : Transmits x y) : D :=
  ⟨(2:ℂ)⁻¹ • (x-y),compat_mul (compat_sub t.pos t.neg) _,
    by rw [tag_mul,tag_sub,t.value,sub_self,mul_zero],
    by rw [tag_mul,tag_sub,t.second,sub_self,mul_zero]⟩

theorem Transmits.recover (t : Transmits x y) :
    t.even.val + t.odd.val = x ∧ t.even.val - t.odd.val = y := by
  change (2:ℂ)⁻¹ • (x+y) + (2:ℂ)⁻¹ • (x-y) = x ∧
    (2:ℂ)⁻¹ • (x+y) - (2:ℂ)⁻¹ • (x-y) = y
  rw [← smul_add,← smul_sub,show x+y+(x-y) = (2:ℂ) • x by rw [two_smul]; abel,
    show x+y-(x-y) = (2:ℂ) • y by rw [two_smul]; abel,
    inv_smul_smul₀ (by norm_num : (2:ℂ) ≠ 0),inv_smul_smul₀ (by norm_num : (2:ℂ) ≠ 0)]
  exact ⟨rfl,rfl⟩

theorem transmits_iff : Transmits x y ↔ ∃ e : E, ∃ o : D, e.val+o.val=x ∧ e.val-o.val=y := by
  refine ⟨fun t => ⟨t.even,t.odd,t.recover⟩,?_⟩
  rintro ⟨e,o,rfl,rfl⟩
  exact sector_matching e o

end LengthGrowth.TwoEnds

#print axioms LengthGrowth.TwoEnds.sector_matching
#print axioms LengthGrowth.TwoEnds.Transmits.recover
#print axioms LengthGrowth.TwoEnds.transmits_iff
