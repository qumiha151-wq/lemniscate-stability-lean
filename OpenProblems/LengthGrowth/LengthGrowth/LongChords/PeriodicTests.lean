import LengthGrowth.LongChords.AdaptiveTests

/-! # Continuous and twice differentiable periodic tests -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000

namespace LengthGrowth
namespace LongChords

section
open Complex (I)
open ActualFlow ActualFlow.ForwardImmersion
variable {c : ClosedFrenetCurve} {r a b h s t x y z u v k M K W E B D : ℝ} {e : ℂ}
namespace Recovery
variable {b c d m M x y s t a h A T ε C : ℝ} {u v f g q l Z X V B R : ℝ → ℝ}
namespace Material
open Evolution Evolution.Sequence
variable {K R₀ : ℝ} {γ : ℝ → ℂ} {z₁ : ForwardImmersion}

namespace Testing
open Phase.Time Evolution.IntervalTests
variable {S : Set ℝ} {A₀ B₀ : ℕ → ℝ → ℝ} {E₀ : Type*}

theorem periodic_avg (i : Periodic f) (s) : Periodic (avg s f) := by
  intro x
  simp only [avg,add_right_comm x 1 s]
  rw [←intervalIntegral.integral_comp_add_right f 1]
  simp only [i _]

theorem periodic_secant (i : Periodic f) (s) : Periodic (secant s f) := by
  intro x
  simp only [secant,add_right_comm x 1 s,i _]

def smoothTest (j : Continuous f) (i : Periodic f) (s : ℝ) : Label.Cubic.Test where
  value := avg s (avg s f)
  d := secant s (avg s f)
  dd := secant s (secant s f)
  first x := avg_prime (avg_cont j _) _ _
  second x := by
    have a := (avg_prime j (x+s) s).comp x ((hasDerivAt_id' x).add_const s)
    have c := (a.sub (avg_prime j x s)).div_const s
    rw [mul_one] at c
    exact c
  continuous := secant_cont (secant_cont j _) _
  pv := periodic_avg (periodic_avg i _) _
  pd := periodic_secant (periodic_avg i _) _

theorem approx_test (j : Continuous f) (i : Periodic f) (q : 0<ε) :
    ∃ w : Label.Cubic.Test,∀ x,|f x-w.value x|≤ε := by
  obtain ⟨δ,a,e⟩ := Metric.uniformContinuousOn_iff.mp
    (isCompact_Icc.uniformContinuousOn_of_continuous
      (j.continuousOn : ContinuousOn f (Icc 0 3))) ε q
  let h := min (δ/3) 1
  have p : 0<h := by unfold h;positivity
  let v := smoothTest j i h
  refine ⟨v,?_⟩
  have r (x : ℝ) (k : x∈Icc (0:ℝ) 1) : |f x-v.value x|≤ε := by
    rw [abs_sub_comm]
    apply avg_close p (avg_cont j _)
    intro y m
    apply avg_close p j
    intro z n
    have l : h≤1 := min_le_right _ _
    have d : h≤δ/3 := min_le_left _ _
    have b : z∈Icc (0:ℝ) 3 := ⟨k.1.trans (m.1.trans n.1),
      by linarith only [k.2,m.2,n.2,l]⟩
    rw [←Real.dist_eq]
    apply le_of_lt (e z b x (show x∈Icc (0:ℝ) 3 from ⟨k.1,by linarith [k.2]⟩) ?_)
    rw [Real.dist_eq,abs_of_nonneg (sub_nonneg.mpr (m.1.trans n.1))]
    linarith only [n.2,m.2,d,a]
  intro x
  obtain ⟨n,k,_⟩ := existsUnique_sub_zsmul_mem_Ico (show (0:ℝ)<1 by norm_num) x 0
  rw [zero_add] at k
  rw [←i.sub_zsmul_eq n,←v.pv.sub_zsmul_eq n]
  exact r _ (Ico_subset_Icc_self k)

end Testing
end Material
end Recovery

end

/-! ## Continuous periodic tests from fields on the closed interval -/

section
open Complex (I)
open ActualFlow ActualFlow.ForwardImmersion
variable {c : ClosedFrenetCurve} {r a b h s t x y z u v k M K W E B D : ℝ} {e : ℂ}
namespace Recovery
variable {b c d m M x y s t a h A T ε C : ℝ} {u v f g q l Z X V B R : ℝ → ℝ}
namespace Material
open Evolution Evolution.Sequence
variable {K R₀ : ℝ} {γ : ℝ → ℂ} {z₁ : ForwardImmersion}

namespace Testing
open Phase.Time Evolution.IntervalTests
variable {S : Set ℝ} {A₀ B₀ : ℕ → ℝ → ℝ} {E₀ : Type*}

def read (z : Field) (t : ℝ) := z ⟨trim t,trim_mem t⟩+
  trim t*(z ⟨0,left_mem_Icc.mpr zero_le_one⟩-z ⟨1,right_mem_Icc.mpr zero_le_one⟩)
def loop (z : Field) (t : ℝ) := read z (Int.fract t)

theorem loop_ct (z : Field) : Continuous (loop z) := by
  have a : Continuous (read z) :=
    (z.continuous.comp (trim_ct.subtype_mk trim_mem)).add (trim_ct.mul continuous_const)
  apply (a.continuousOn (s:=Icc 0 1)).comp_fract''
  have i : trim 0=0 := trim_eq (left_mem_Icc.mpr zero_le_one)
  have j : trim 1=1 := trim_eq (right_mem_Icc.mpr zero_le_one)
  simp only [read,i,j]
  ring

theorem loop_period (z : Field) : Periodic (loop z) :=
  fun t => by simp only [loop,Int.fract_add_one]

theorem loop_exact (a : ContinuousOn f (Icc 0 1)) (i : Periodic f) (t) :
    loop (field f) t=f t := by
  have j : f 1=f 0 := by simpa only [zero_add] using i 0
  have k := trim_eq (show Int.fract t∈Icc (0:ℝ) 1 from
    ⟨Int.fract_nonneg t,(Int.fract_lt_one t).le⟩)
  have l := i.sub_zsmul_eq (x:=t) ⌊t⌋
  simp only [loop,read,field_eq a,k,j,sub_self,mul_zero,add_zero]
  simpa only [Int.fract,zsmul_eq_mul,mul_one] using l

theorem loop_dist (u v : Field) (t) : dist (loop u t) (loop v t)≤3*dist u v := by
  let s := Int.fract t
  let x : Icc (0:ℝ) 1 := ⟨trim s,trim_mem s⟩
  let a : Icc (0:ℝ) 1 := ⟨0,left_mem_Icc.mpr zero_le_one⟩
  let b : Icc (0:ℝ) 1 := ⟨1,right_mem_Icc.mpr zero_le_one⟩
  have h (z) := abs_le.mp (show |u z-v z|≤dist u v from
    (Real.dist_eq _ _).symm.trans_le (ContinuousMap.dist_apply_le_dist _))
  change dist (u x+x.val*(u a-u b)) (v x+x.val*(v a-v b))≤_
  rw [Real.dist_eq,abs_le]
  constructor <;> linarith only [(h x).1,(h x).2,
    mul_le_mul_of_nonneg_left (h a).1 x.property.1,
    mul_le_mul_of_nonneg_left (h a).2 x.property.1,
    mul_le_mul_of_nonneg_left (h b).1 x.property.1,
    mul_le_mul_of_nonneg_left (h b).2 x.property.1,
    mul_le_mul_of_nonneg_right x.property.2 (dist_nonneg (x:=u) (y:=v))]

end Testing
end Material
end Recovery

end

end LongChords

end LengthGrowth

#print axioms LengthGrowth.LongChords.Recovery.Material.Testing.approx_test
#print axioms LengthGrowth.LongChords.Recovery.Material.Testing.loop_ct
#print axioms LengthGrowth.LongChords.Recovery.Material.Testing.loop_exact
#print axioms LengthGrowth.LongChords.Recovery.Material.Testing.loop_dist
