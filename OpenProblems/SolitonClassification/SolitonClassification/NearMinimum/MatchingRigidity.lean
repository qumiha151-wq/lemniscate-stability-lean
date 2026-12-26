import SolitonClassification.NearMinimum.TerminalResponse

/-! # Rigidity from the four scalar matching relations -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000

namespace ClosedSimilarity.Limits
namespace NearMinimum

section
open Spiral PhaseOrder
namespace Cubic

variable {k b d r : ℕ → ℝ} {F G : ℕ → Arc} {σ H D U K a C t ε : ℝ} {φ : ℕ → ℕ}
variable {U' B L L' θ θ' : ℝ} {F' G' : ℕ → Arc}
variable {s r' s' x y x' y' : ℕ → ℝ}

def ray (x : ℝ) : ℂ := Complex.exp (x*Complex.I)

theorem ray_zero : ray 0=1 := by simp [ray]
theorem ray_add (u v : ℝ) : ray (u+v)=ray u*ray v := by
  rw [ray,ray,ray,Complex.ofReal_add,add_mul,Complex.exp_add]
theorem ray_sub (u v : ℝ) : ray (u-v)=ray u/ray v := by
  rw [ray,ray,ray,Complex.ofReal_sub,sub_mul,Complex.exp_sub]
theorem ray_ne (u : ℝ) : ray u≠0 := Complex.exp_ne_zero _
theorem ray_sin {u : ℝ} (p : ray u=1) : Real.sin u=0 := by
  rw [←Complex.exp_ofReal_mul_I_im,←ray,p,Complex.one_im]

theorem collapses (p : Vary d x y θ L) (j : L≠0) : Tendsto d atTop (𝓝 0) := by
  have h := (p.right.sub p.left).div p.real j
  rw [sub_self,zero_div] at h
  refine h.congr' ?_
  filter_upwards [p.real.eventually_ne j] with n e
  have a : y n-x n≠0 := fun i => e (by rw [i,zero_div])
  rw [Pi.div_apply,div_div_eq_mul_div, mul_div_cancel_left₀ _ a]

/-- The radial and wave turns enter only via their complex phases.
No fixed integer branch for the angle is needed. -/
theorem no_turn (p : Vary d x y θ L) (h : Tendsto (change d r s) atTop (𝓝 0))
    (e : ∀ᶠ n in atTop, ray (x n+r n)=ray (y n+s n)) : L=0 := by
  by_contra j
  let z := fun n => y n+s n-(x n+r n)
  have m : Tendsto (fun n => z n/d n) atTop (𝓝 L) := by
    have b := p.real.add h
    rw [add_zero] at b
    exact b.congr fun _ => by unfold change z;ring
  have l := (collapses p j).mul m
  rw [zero_mul] at l
  have v : Vary d (fun _ => 0) z 0 L := by
    refine Vary.of_real tendsto_const_nhds (l.congr' ?_) ?_
    · filter_upwards [m.eventually_ne j] with n w
      exact mul_div_cancel₀ _ (show d n≠0 from fun i => w (by rw [i,div_zero]))
    simpa only [sub_zero] using m
  have u := (v.apply_real (Real.hasStrictDerivAt_sin 0)).real
  rw [Real.cos_zero,mul_one] at u
  apply j
  refine tendsto_nhds_unique u (tendsto_const_nhds.congr' ?_)
  filter_upwards [e] with n a
  have i := ray_sin (u:=z n) (by rw [show z n=y n+s n-(x n+r n) from rfl,
    ray_sub,a,div_self (ray_ne _)])
  simp only [i,Real.sin_zero,sub_self,zero_div]

end Cubic

end

/-! ## Four scalar consequences of physical matching at a common phase -/

section
open Spiral PhaseOrder
namespace Cubic

variable {k b d r : ℕ → ℝ} {F G : ℕ → Arc} {σ H D U K a C t ε : ℝ} {φ : ℕ → ℕ}
variable {U' B L L' θ θ' : ℝ} {F' G' : ℕ → Arc}
variable {s r' s' x y x' y' : ℕ → ℝ}

/-- Exact matching at the common phase. The factors are the relative
cut radii and their 4/3 powers, the latter encoded by inverse P. -/
structure Meet (t r r' x x' : ℝ) (f g : Arc) : Prop where
  amplitude : r*f.m t=r'*g.m t
  longitude : r*f.W t= -(r'*g.W t)
  latitude : f.P⁻¹*f.impact t= -(g.P⁻¹*g.impact t)
  angular : ray (x+f.L t)=ray (x'+g.L t)

def Matches (b r r' x x' : ℕ → ℝ) (F G : ℕ → Arc) :=
  ∀ᶠ n in atTop, Meet (b n) (r n) (r' n) (x n) (x' n) (F n) (G n)

theorem Trial.turn (p : Trial H σ k b d F G B U K) :
    Tendsto (change d (fun n => (F n).L (b n)) (fun n => (G n).L (b n))) atTop (𝓝 0) :=
  (p.travel.angular p.inlet.angle).terminal p.long

variable {τ : ℝ}

theorem equal_turns (v : Trial H σ k b d F G B U K)
    (w : Trial H τ k b d F' G' B U' K)
    (i : Vary d x y θ L) (j : Vary d x' y' θ' L')
    (a : Matches b r r' x x' F F') (c : Matches b s s' y y' G G') :
    L=L' := by
  have u := v.turn.sub w.turn
  rw [sub_self] at u
  apply sub_eq_zero.mp
  apply no_turn (r:=fun n => (F n).L (b n)-(F' n).L (b n))
    (s:=fun n => (G n).L (b n)-(G' n).L (b n)) (i.minus j)
  · exact u.congr fun _ => by unfold change;ring
  filter_upwards [a,c] with n k l
  rw [show x n-x' n+((F n).L (b n)-(F' n).L (b n))=
    x n+(F n).L (b n)-(x' n+(F' n).L (b n)) by ring,
    show y n-y' n+((G n).L (b n)-(G' n).L (b n))=
    y n+(G n).L (b n)-(y' n+(G' n).L (b n)) by ring,
    ray_sub,ray_sub,k.angular,l.angular,div_self (ray_ne _),div_self (ray_ne _)]

theorem equal_radii (v : Trial H σ k b d F G B U K)
    (w : Trial H τ k b d F' G' B U' K)
    (i : Vary d r s 1 U) (j : Vary d r' s' 1 U')
    (a : Matches b r r' x x' F F') (c : Matches b s s' y y' G G') :
    U=0 ∧ U'=0 := by
  apply cancel (v.support i) (w.support j) (v.longitudinal i) (w.longitudinal j)
  · filter_upwards [a,c] with n k l
    rw [change,change,out,out,out,out,k.amplitude,l.amplitude]
  filter_upwards [a,c] with n k l
  rw [Pi.neg_apply,change,change,out,out,out,out,k.longitude,l.longitude]
  ring

theorem equal_pitch (v : Trial H σ k b d F G B 0 K)
    (w : Trial H τ k b d F' G' B 0 K)
    (a : Matches b r r' x x' F F') (c : Matches b s s' y y' G G') : K=0 := by
  have p := v.transverse rfl
  have q := w.transverse rfl
  refine (cancel p p p q EventuallyEq.rfl ?_).1
  filter_upwards [a,c] with n k l
  simp only [Pi.neg_apply,change,out,sideScale,k.latitude,l.latitude]
  ring

/-- Closed, phase-matched pairs have no nonzero response in any of
the four radial coordinates used in the marked alternative. -/
theorem rigidity (v : Trial H σ k b d F G B U K)
    (w : Trial H τ k b d F' G' B U' K)
    (g : Vary d r s 1 U) (h : Vary d r' s' 1 U')
    (i : Vary d x y θ L) (j : Vary d x' y' θ' L')
    (a : Matches b r r' x x' F F') (c : Matches b s s' y y' G G') :
    U=0 ∧ U'=0 ∧ K=0 ∧ L=L' := by
  obtain ⟨rfl,rfl⟩ := equal_radii v w g h a c
  exact ⟨rfl,rfl,equal_pitch v w a c,equal_turns v w i j a c⟩

end Cubic

end

end NearMinimum

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.NearMinimum.Cubic.no_turn
#print axioms ClosedSimilarity.Limits.NearMinimum.Cubic.equal_radii
#print axioms ClosedSimilarity.Limits.NearMinimum.Cubic.equal_pitch
#print axioms ClosedSimilarity.Limits.NearMinimum.Cubic.equal_turns
#print axioms ClosedSimilarity.Limits.NearMinimum.Cubic.rigidity
