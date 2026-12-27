import LengthGrowth.LongChords.ChordTransport

/-! # A signed correction from splitting chords at the point of concentration -/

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

namespace Balance
open Label Label.Geometry Dissipation Average Equation
variable {k₁ : ℕ → ℝ} {ps : ∀ n,Flow T (k₁ n) M} {u₁ : Batch ps c C}
  {P : ℝ} {Y₁ Y₂ Y U : ℝ → ℝ → ℝ} {τ m₁ : ℝ → ℝ} {φ ψ : ℝ → ℝ}
  {J : Projection} {ν : ℝ → Field → ℝ} {B α : ℝ} {Q : Field} {L₁ : Field → ℝ}

variable {U₁ U₂ : ℝ → ℝ → ℝ} {κ : ℝ} {χ : ℝ → ℝ}
  {A₁ A₂ : ℝ → ℝ → ℝ → ℝ} {D₁ : ℝ → ℝ}

structure Slice (C : ℝ) (X V : ℝ → ℝ) : Prop where
  cap : 0≤C
  one : LipschitzWith C.toNNReal X
  two : LipschitzWith C.toNNReal V
  left : Periodic X
  right : Periodic V

theorem Slice.flip (d : Slice C X V) : Slice C V X :=
  ⟨d.cap,d.two,d.one,d.right,d.left⟩

def bare (κ : ℝ) (X V : ℝ → ℝ) (h x) :=
  shell (κ*h) (X (x+h)-X x) (V (x+h)-V x)

def endpoints (κ : ℝ) (X V : ℝ → ℝ) (w h) :=
  bare κ X V h w+bare κ X V h (w-h)

def remainder (κ : ℝ) (X V : ℝ → ℝ) (h w) :=
  back h (bare κ X V h) w-prim (endpoints κ X V w) h

def correction (κ : ℝ) (X V : ℝ → ℝ) (h w) :=
  remainder κ X V h w/(h*√h)

theorem shell_nonneg (κ a b) : 0≤shell κ a b := Real.sqrt_nonneg _

theorem shell_triangle (a b c x y z : ℝ) :
    shell (c+z) (a+x) (b+y)≤shell c a b+shell z x y := by
  let r := shell c a b
  let t := shell z x y
  have l : 0≤r := shell_nonneg _ _ _
  have n : 0≤t := shell_nonneg _ _ _
  have s : (a*x+b*y+c*z)^2≤(r^2*t^2)^2 := by
    rw [mul_pow,←pow_mul,←pow_mul,show 2*2=4 by decide]
    unfold r t
    rw [shell_pow,shell_pow]
    nlinarith only [sq_nonneg (a*y-b*x),sq_nonneg (a*z-c*x),sq_nonneg (b*z-c*y)]
  have q : a*x+b*y+c*z≤r^2*t^2 := le_of_sq_le_sq s (by positivity)
  have u : (a+x)^2+(b+y)^2+(c+z)^2≤(r^2+t^2)^2 := by
    have h : r^4=a^2+b^2+c^2 := shell_pow _ _ _
    have k : t^4=x^2+y^2+z^2 := shell_pow _ _ _
    nlinarith only [q,h,k]
  have j : shell (c+z) (a+x) (b+y)^2≤r^2+t^2 := by
    rw [shell_sq]
    exact (Real.sqrt_le_iff).mpr ⟨by positivity,u⟩
  apply le_of_sq_le_sq _ (add_nonneg l n)
  exact j.trans (by nlinarith only [mul_nonneg l n])

theorem shell_scale (a b κ : ℝ) (v : 0<h) :
    shell (κ*h) (a*h) (b*h)=√h*shell κ a b := by
  have q := shell_nonneg κ a b
  apply (sq_eq_sq₀ (shell_nonneg _ _ _) (mul_nonneg (Real.sqrt_nonneg h) q)).mp
  rw [shell_sq,mul_pow (√h),Real.sq_sqrt v.le,shell_sq,
    show (a*h)^2+(b*h)^2+(κ*h)^2=h^2*(a^2+b^2+κ^2) by ring,
    Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq v.le]

theorem bare_scale (κ X V x) (v : 0<h) :
    bare κ X V h x=√h*shell κ (secant h X x) (secant h V x) := by
  rw [←shell_scale _ _ κ v,secant,secant,div_mul_cancel₀ _ v.ne',div_mul_cancel₀ _ v.ne']
  rfl

theorem bare_split (κ X V h x w) :
    bare κ X V h x≤bare κ X V (w-x) x+bare κ X V (x+h-w) w := by
  unfold bare
  rw [show x+(w-x)=w by ring,show w+(x+h-w)=x+h by ring]
  have b := shell_triangle (X w-X x) (V w-V x) (κ*(w-x)) (X (x+h)-X w)
    (V (x+h)-V w) (κ*(x+h-w))
  rw [show κ*(w-x)+κ*(x+h-w)=κ*h by ring,show X w-X x+(X (x+h)-X w)=X (x+h)-X x by ring,
    show V w-V x+(V (x+h)-V w)=V (x+h)-V x by ring] at b
  exact b

end Balance
end Material
end Recovery

end

/-! ## A signed remainder for chords crossing a point -/

section
open Complex (I)
open ActualFlow ActualFlow.ForwardImmersion
variable {c : ClosedFrenetCurve} {r a b h s t x y z u v k M K W E B D : ℝ} {e : ℂ}
namespace Recovery
variable {b c d m M x y s t a h A T ε C : ℝ} {u v f g q l Z X V B R : ℝ → ℝ}
namespace Material
open Evolution Evolution.Sequence
variable {K R₀ : ℝ} {γ : ℝ → ℂ} {z₁ : ForwardImmersion}

namespace Balance
open Label Label.Geometry Dissipation Average Equation
variable {k₁ : ℕ → ℝ} {ps : ∀ n,Flow T (k₁ n) M} {u₁ : Batch ps c C}
  {P : ℝ} {Y₁ Y₂ Y U : ℝ → ℝ → ℝ} {τ m₁ : ℝ → ℝ} {φ ψ : ℝ → ℝ}
  {J : Projection} {ν : ℝ → Field → ℝ} {B α : ℝ} {Q : Field} {L₁ : Field → ℝ}

variable {U₁ U₂ : ℝ → ℝ → ℝ} {κ : ℝ} {χ : ℝ → ℝ}
  {A₁ A₂ : ℝ → ℝ → ℝ → ℝ} {D₁ : ℝ → ℝ}

theorem bare_ct (u : Continuous X) (v : Continuous V) (κ) :
    Continuous (Function.uncurry (bare κ X V)) := by
  have w : Continuous (fun z : ℝ × ℝ => z.2+z.1) := continuous_snd.add continuous_fst
  exact (((((u.comp w).sub (u.comp continuous_snd)).pow 2).add
    (((v.comp w).sub (v.comp continuous_snd)).pow 2)).add
      ((continuous_const.mul continuous_fst).pow 2)).sqrt.sqrt

theorem bare_fix (u : Continuous X) (v : Continuous V) (κ h) :
    Continuous (bare κ X V h) :=
  (bare_ct u v κ).comp (continuous_const.prodMk continuous_id)

theorem ends_ct (u : Continuous X) (v : Continuous V) (κ w) :
    Continuous (endpoints κ X V w) :=
  ((bare_ct u v κ).comp (continuous_id.prodMk continuous_const)).add
    ((bare_ct u v κ).comp (continuous_id.prodMk (continuous_const.sub continuous_id)))

theorem remainder_nonpos (d : Slice C X V) (p : 0<h) (κ w) :
    remainder κ X V h w≤0 := by
  let l := fun r => bare κ X V r (w-r)
  let u := fun r => bare κ X V r w
  have e := bare_ct d.one.continuous d.two.continuous κ
  have i : Continuous l := e.comp (continuous_id.prodMk (continuous_const.sub continuous_id))
  have j : Continuous u := e.comp (continuous_id.prodMk continuous_const)
  have s : (∫ x in w-h..w,l (w-x))=prim l h := by
    rw [intervalIntegral.integral_comp_sub_left,sub_self,sub_sub_cancel]
    rfl
  have t : (∫ x in w-h..w,u (x-(w-h)))=prim u h := by
    rw [intervalIntegral.integral_comp_sub_right,sub_self,sub_sub_cancel]
    rfl
  have a : Continuous (fun x => l (w-x)) := i.comp (continuous_const.sub continuous_id)
  have b : Continuous (fun x => u (x-(w-h))) := j.comp (continuous_id.sub continuous_const)
  have f := bare_fix d.one.continuous d.two.continuous κ h
  apply sub_nonpos.mpr
  calc
    _ ≤ ∫ x in w-h..w,l (w-x)+u (x-(w-h)) := by
      apply intervalIntegral.integral_mono_on (sub_le_self _ p.le) (f.intervalIntegrable _ _)
        ((a.add b).intervalIntegrable _ _)
      intro x _
      simp only [Pi.add_apply,l,u,sub_sub_cancel,show x-(w-h)=x+h-w by ring]
      exact bare_split _ _ _ _ _ _
    _ = _ := by
      rw [intervalIntegral.integral_add (a.intervalIntegrable _ _) (b.intervalIntegrable _ _),
        s,t,add_comm]
      exact (intervalIntegral.integral_add (j.intervalIntegrable _ _) (i.intervalIntegrable _ _)).symm

end Balance
end Material
end Recovery

end

/-! ## Uniform bounds at every spatial point and every positive scale -/

section
open Complex (I)
open ActualFlow ActualFlow.ForwardImmersion
variable {c : ClosedFrenetCurve} {r a b h s t x y z u v k M K W E B D : ℝ} {e : ℂ}
namespace Recovery
variable {b c d m M x y s t a h A T ε C : ℝ} {u v f g q l Z X V B R : ℝ → ℝ}
namespace Material
open Evolution Evolution.Sequence
variable {K R₀ : ℝ} {γ : ℝ → ℂ} {z₁ : ForwardImmersion}

namespace Balance
open Label Label.Geometry Dissipation Average Equation
variable {k₁ : ℕ → ℝ} {ps : ∀ n,Flow T (k₁ n) M} {u₁ : Batch ps c C}
  {P : ℝ} {Y₁ Y₂ Y U : ℝ → ℝ → ℝ} {τ m₁ : ℝ → ℝ} {φ ψ : ℝ → ℝ}
  {J : Projection} {ν : ℝ → Field → ℝ} {B α : ℝ} {Q : Field} {L₁ : Field → ℝ}

variable {U₁ U₂ : ℝ → ℝ → ℝ} {κ : ℝ} {χ : ℝ → ℝ}
  {A₁ A₂ : ℝ → ℝ → ℝ → ℝ} {D₁ : ℝ → ℝ}

def roof (C κ : ℝ) := shell κ C C

theorem roof_pos (C) (k : 0<κ) : 0<roof C κ := shell_pos k C C

theorem short_edge (p : 0≤C) (u : LipschitzWith C.toNNReal X) (h x) :
    |secant h X x|≤C := by
  by_cases a : h=0
  · simpa [secant,a] using p
  have r := u.dist_le_mul (x+h) x
  rw [Real.dist_eq,Real.dist_eq,Real.coe_toNNReal _ p,add_sub_cancel_left] at r
  rw [secant,abs_div,div_le_iff₀ (abs_pos.mpr a)]
  exact r

theorem short_deriv (p : 0≤C) (u : LipschitzWith C.toNNReal X) (x) :
    |deriv X x|≤C := by
  simpa only [Real.norm_eq_abs,Real.coe_toNNReal _ p] using norm_deriv_le_of_lipschitz (x₀:=x) u

theorem shell_cap (p : |a|≤C) (q : |b|≤C) (κ) : shell κ a b≤roof C κ := by
  have r := pow_le_pow_left₀ (abs_nonneg _) p 2
  have t := pow_le_pow_left₀ (abs_nonneg _) q 2
  rw [sq_abs] at r t
  exact Real.sqrt_le_sqrt (Real.sqrt_le_sqrt (add_le_add (add_le_add r t) le_rfl))

theorem Slice.roof (d : Slice C X V) (κ h x) :
    shell κ (secant h X x) (secant h V x)≤Balance.roof C κ :=
  shell_cap (short_edge d.cap d.one h x) (short_edge d.cap d.two h x) κ

theorem bare_cap (d : Slice C X V) (p : 0≤h) (κ x) :
    |bare κ X V h x|≤√h*roof C κ := by
  rcases p.eq_or_lt with e|e
  · simp [←e,bare,shell]
  rw [bare_scale κ X V x e,abs_of_nonneg (mul_nonneg (Real.sqrt_nonneg _) (shell_nonneg _ _ _))]
  exact mul_le_mul_of_nonneg_left (d.roof κ h x) (Real.sqrt_nonneg _)

theorem correction_range (d : Slice C X V) (p : 0<h) (κ w) :
    correction κ X V h w∈Icc (-(2*roof C κ)) 0 := by
  have q : 0<h*√h := by positivity
  refine ⟨(le_div_iff₀ q).mpr ?_,div_nonpos_of_nonpos_of_nonneg (remainder_nonpos d p κ w) q.le⟩
  have a : 0≤back h (bare κ X V h) w :=
    intervalIntegral.integral_nonneg (sub_le_self _ p.le) (fun _ _ => shell_nonneg _ _ _)
  have b : prim (endpoints κ X V w) h≤2*(√h*roof C κ)*h := by
    have i := ends_ct d.one.continuous d.two.continuous κ w
    have j : prim (endpoints κ X V w) h≤∫ _ in (0:ℝ)..h,2*(√h*roof C κ) := by
      apply intervalIntegral.integral_mono_on p.le (i.intervalIntegrable _ _) intervalIntegrable_const
      intro r t
      have l (x) : bare κ X V r x≤√h*roof C κ :=
        ((le_abs_self _).trans (bare_cap d t.1 _ _)).trans (mul_le_mul_of_nonneg_right
          (Real.sqrt_le_sqrt t.2) (shell_nonneg _ _ _))
      rw [two_mul]
      exact add_le_add (l _) (l _)
    simpa only [intervalIntegral.integral_const,sub_zero,smul_eq_mul,mul_comm h] using j
  unfold remainder
  linarith only [a,b]

end Balance
end Material
end Recovery

end

/-! ## Estimates for the chord differential -/

section
open Complex (I)
open ActualFlow ActualFlow.ForwardImmersion
variable {c : ClosedFrenetCurve} {r a b h s t x y z u v k M K W E B D : ℝ} {e : ℂ}
namespace Recovery
variable {b c d m M x y s t a h A T ε C : ℝ} {u v f g q l Z X V B R : ℝ → ℝ}
namespace Material
open Evolution Evolution.Sequence
variable {K R₀ : ℝ} {γ : ℝ → ℂ} {z₁ : ForwardImmersion}

namespace Balance
open Label Label.Geometry Dissipation Average Equation
variable {k₁ : ℕ → ℝ} {ps : ∀ n,Flow T (k₁ n) M} {u₁ : Batch ps c C}
  {P : ℝ} {Y₁ Y₂ Y U : ℝ → ℝ → ℝ} {τ m₁ : ℝ → ℝ} {φ ψ : ℝ → ℝ}
  {J : Projection} {ν : ℝ → Field → ℝ} {B α : ℝ} {Q : Field} {L₁ : Field → ℝ}

variable {U₁ U₂ : ℝ → ℝ → ℝ} {κ : ℝ} {χ : ℝ → ℝ}
  {A₁ A₂ : ℝ → ℝ → ℝ → ℝ} {D₁ : ℝ → ℝ}

theorem floor_shell (κ a b) : √|κ|≤shell κ a b := by
  apply Real.sqrt_le_sqrt
  rw [←Real.sqrt_sq_eq_abs]
  exact Real.sqrt_le_sqrt (le_add_of_nonneg_left (by positivity))

theorem first_shell (κ a b) : |a|≤shell κ a b^2 := by
  rw [shell_sq,←Real.sqrt_sq_eq_abs]
  exact Real.sqrt_le_sqrt ((le_add_of_nonneg_right (sq_nonneg b)).trans
    (le_add_of_nonneg_right (sq_nonneg κ)))

theorem sensitivity_bound (k : 0<κ) (a b) :
    |sensitivity κ a b|≤1/(2*√κ) := by
  have e := shell_pos k a b
  have p := floor_shell κ a b
  rw [abs_of_pos k] at p
  rw [sensitivity,abs_div,abs_of_pos (by positivity : 0<2*shell κ a b^3)]
  apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
  rw [one_mul,show 2*shell κ a b^3=shell κ a b^2*(2*shell κ a b) by ring]
  exact mul_le_mul (first_shell _ _ _) (by gcongr) (by positivity) (by positivity)

theorem secant_limit (i : DifferentiableAt ℝ X x) :
    Tendsto (fun h => secant h X x) (𝓝[>] 0) (𝓝 (deriv X x)) := by
  have r := hasDerivAt_iff_tendsto_slope_zero.mp i.hasDerivAt
  apply Tendsto.mono_left _ (show 𝓝[>] (0:ℝ)≤𝓝[≠] (0:ℝ) from nhdsGT_le_nhdsNE _)
  simpa only [secant,smul_eq_mul,inv_mul_eq_div] using r

end Balance
end Material
end Recovery

end

end LongChords

end LengthGrowth

#print axioms LengthGrowth.LongChords.Recovery.Material.Balance.Slice.flip
#print axioms LengthGrowth.LongChords.Recovery.Material.Balance.shell_nonneg
#print axioms LengthGrowth.LongChords.Recovery.Material.Balance.shell_triangle
#print axioms LengthGrowth.LongChords.Recovery.Material.Balance.shell_scale
#print axioms LengthGrowth.LongChords.Recovery.Material.Balance.bare_scale
#print axioms LengthGrowth.LongChords.Recovery.Material.Balance.bare_split
#print axioms LengthGrowth.LongChords.Recovery.Material.Balance.bare_ct
#print axioms LengthGrowth.LongChords.Recovery.Material.Balance.bare_fix
#print axioms LengthGrowth.LongChords.Recovery.Material.Balance.ends_ct
#print axioms LengthGrowth.LongChords.Recovery.Material.Balance.remainder_nonpos
#print axioms LengthGrowth.LongChords.Recovery.Material.Balance.roof_pos
#print axioms LengthGrowth.LongChords.Recovery.Material.Balance.short_edge
#print axioms LengthGrowth.LongChords.Recovery.Material.Balance.short_deriv
#print axioms LengthGrowth.LongChords.Recovery.Material.Balance.shell_cap
#print axioms LengthGrowth.LongChords.Recovery.Material.Balance.Slice.roof
#print axioms LengthGrowth.LongChords.Recovery.Material.Balance.bare_cap
#print axioms LengthGrowth.LongChords.Recovery.Material.Balance.correction_range
#print axioms LengthGrowth.LongChords.Recovery.Material.Balance.floor_shell
#print axioms LengthGrowth.LongChords.Recovery.Material.Balance.first_shell
#print axioms LengthGrowth.LongChords.Recovery.Material.Balance.sensitivity_bound
#print axioms LengthGrowth.LongChords.Recovery.Material.Balance.secant_limit
