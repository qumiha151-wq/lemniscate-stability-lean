import Migration.Carrier.MovingDensity.FullMassBounds

/-! # Eliminate the separate low-frequency boundary problem by reusing the full thin inverse -/

noncomputable section
open Set Filter MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
namespace MigrationGeometry.Carrier
set_option maxHeartbeats 480000
set_option backward.isDefEq.respectTransparency false
namespace MovingDensity

section
open MigrationGeometry.Density
variable {u v : Phase} {μ N d x q K L : ℝ}
variable {w : ℂ} {s : State} {f : Data}
variable {c : Chart}
variable {g : Data} {n : ℕ}
variable {A B k : ℝ} {i j : ℕ} {y : ℝ → State} {z : ℝ → Data}
variable {a b : ℝ} {g₁ g₂ : ℝ → ℂ}
variable {D : Split}

def dropHeight (f : Data) : Data :=
  ⟨fun i => if i=.G then 0 else f.val i,by
    intro i
    by_cases j : i=.G
    · simp only [j,if_true]
      exact ⟨fun _ => rfl,fun _ => (mul_zero _).symm⟩
    · simp only [if_neg j]
      exact symmetry_data f i⟩

def Split.low (D : Split) := dropHeight (D.flat + weight 0 D.ramp)

theorem Split.low_G (D : Split) : D.low.val .G=0 := by simp [low,dropHeight]

theorem Split.low_eval (D : Split) (i : Row) (h : i≠.G) (x : ℝ) :
    D.low.val i x = D.flat.val i x + (↑|sin x|:ℂ)*D.ramp.val i x := by
  unfold low dropHeight
  simp only [if_neg h]
  change D.flat.val i x + (weight 0 D.ramp).val i x = _
  rw [weight_apply,R,add_zero]

theorem Split.Five.low_cost (h : D.Five μ N) (p : 0<d) (m : 0<μ) :
    Input d μ D.low N := by
  refine ⟨h.pos,fun i x => ?_⟩
  by_cases j : i=.G
  · subst i
    rw [D.low_G,show (0:BC) x=0 from rfl,norm_zero]
    exact mul_nonneg h.pos (Wpos p m _ _).le
  rw [D.low_eval i j x]
  apply (norm_add_le _ _).trans
  rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_abs]
  apply le_trans _ ((h.fits p).2 i x)
  exact add_le_add (le_add_of_nonneg_left (by have := Rpos p x; positivity))
    (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right p.le) (norm_nonneg _))

theorem Split.Five.low_defect (h : D.Five μ N) (p : 0<d) (i : Row) (j : i≠.G) (x : ℝ) :
    (D.load d).val i x = D.low.val i x+(d:ℂ)*D.ramp.val i x := by
  have z : D.pole.val i=0 := by
    cases i
    · contradiction
    · exact h.noJ
    · exact h.noP
  have e := D.eval p 0 i x
  rw [curve,exp_zero,mul_one,factor_zero,z,show (0:BC) x=0 from rfl] at e
  rw [e,D.low_eval i j x,Complex.ofReal_add]
  ring

def frozen (d : ℝ) (w : ℂ) (f : Data) := response d w (fun _ => f)

theorem Input.frozen (h : Input d μ f N) (a : Params d w)
    (m : 0<μ) (l : μ^2=1+|w.im|) :
    Symbol d μ (MovingDensity.frozen d w f) (loss d*N) (inverseRate d) := by
  have c : 0≤loss d := zero_le_one.trans a.loss_ge
  refine ⟨mul_nonneg c h.pos,by unfold inverseRate; positivity,
    a.response_smooth contDiffAt_const,fun n => ?_⟩
  apply (a.fixed_bound m l h n).mono
  unfold inverseRate major
  rw [mul_pow,pow_succ]
  exact le_of_eq (by ring)

end

/-! ## The same zero-thickness pair computed at any admissible positive reference value -/

section
open MigrationGeometry.Density
variable {u v : Phase} {μ N d x q K L : ℝ}
variable {w : ℂ} {s : State} {f : Data}
variable {c : Chart}
variable {g : Data} {n : ℕ}
variable {A B k : ℝ} {i j : ℕ} {y : ℝ → State} {z : ℝ → Data}
variable {g₁ g₂ : ℝ → ℂ}
variable {D : Split}
variable {e : ℝ}

def tilt (p : ℂ) (s : State) := s.val .z 0 + p*s.val .b 0

def massError (p : ℂ) (s : State) (x : ℝ) := p *
  (wave x * tilt p s - (co x*s.val .z x + si x*s.val .y x))

def fluxError (p w : ℂ) (s : State) (x : ℝ) := w * (p *
  (co x*s.val .y x + si x*co x*tilt p s))

namespace Params
variable (a : Params d w)

def actual (f : Data) := a.phase (a.right f)

theorem period (f : Data) : (a.actual f).Periodic :=
  (a.solves (a.right f)).2.2.2.2.2

theorem reference (b : Params e w) (z : f.val .G=0) :
    core (a.actual f)=core (b.actual f) ∧ stream (a.actual f)=stream (b.actual f) := by
  have v : forcing (a.actual f)=forcing (b.actual f) := by
    funext x
    change (d:ℂ)*co x*f.val .G x+f.val .J x=(e:ℂ)*co x*f.val .G x+f.val .J x
    simp only [z,show (0:BC) x=0 from rfl,mul_zero]
  obtain ⟨c,l,_⟩ := common (b.period f) (a.period f) b.shift rfl v rfl
  exact ⟨c,l⟩

include a in
theorem bare_mass (b : Params e w) (z : f.val .G=0) (x : ℝ) :
    wm d x*(inverse d w f).val .b x = core (b.actual f) x +
      massError d (inverse d w f) x := by
  have g := density_split (a.actual f) x
  rw [(a.reference b z).1] at g
  let s := inverse d w f
  change wm d x*s.val .b x+2*d*co x*s.val .z x =
    core (b.actual f) x + (d:ℂ)*(co x*s.val .z x-si x*s.val .y x+wave x * tilt d s) at g
  unfold massError
  change wm d x*s.val .b x = _ + (d:ℂ)*(wave x*tilt d s -
    (co x*s.val .z x+si x*s.val .y x))
  linear_combination g

include a in
theorem actual_flux (b : Params e w) (z : f.val .G=0) (x : ℝ) :
    (inverse d w f).val .current x = w*stream (b.actual f) x +
      fluxError d w (inverse d w f) x := by
  have g := stream_split (a.actual f) x
  rw [(a.reference b z).2] at g
  have j := (div_eq_iff a.freq_ne).mp g
  let s := inverse d w f
  change s.val .current x=(stream (b.actual f) x+d*
    (co x*s.val .y x+si x*co x*tilt d s))*w at j
  unfold fluxError
  rw [j]
  ring

theorem reference_deriv (f : Data) (x : ℝ) :
    HasDerivAt (fun q => w * stream (a.actual f) q)
      (w*(core (a.actual f) x + f.val .P x)) x :=
  (current_source (a.actual f) x).const_mul w

end Params

end

/-! ## An exact low-frequency reduction with arbitrary replacement height slope -/

section
open MigrationGeometry.Density
variable {u v : Phase} {μ N d x q K L : ℝ}
variable {w : ℂ} {s : State} {f : Data}
variable {c : Chart}
variable {g : Data} {n : ℕ}
variable {A B k : ℝ} {i j : ℕ} {y : ℝ → State} {z : ℝ → Data}
variable {a b : ℝ} {g₁ g₂ : ℝ → ℂ}
variable {D : Split}
variable {e : ℝ}

def initialFlux (b : Params e w) (D : Split) (x : ℝ) := w*stream (b.actual D.low) x
def initialMass (b : Params e w) (D : Split) (x : ℝ) :=
  core (b.actual D.low) x + D.low.val .P x

theorem initial_deriv (b : Params e w) (D : Split) (x : ℝ) :
    HasDerivAt (initialFlux b D) (w * initialMass b D x) x :=
  b.reference_deriv D.low x

def fluxRemainder (p w : ℂ) (s : State) (D : Split) (x : ℝ) :=
  fluxError p w s x - p*D.ramp.val .J x

def excessMass (p : ℂ) (s : State) (D : Split) (x : ℝ) :=
  massError p s x + p*D.ramp.val .P x

theorem Split.Five.middle (h : D.Five μ N) (a : Params d w) (b : Params e w)
    (x : ℝ) :
    let s := inverse d w D.low
    wm d x * (s.val .bq x + 2*co x*s.val .r x) =
      initialFlux b D x + (D.load d).val .J x + fluxRemainder d w s D x := by
  dsimp only
  rw [eqJ a (a.right D.low),sub_add_cancel,mul_div_cancel₀ _ (a.mass_ne x),
    a.actual_flux b D.low_G,h.low_defect a.pos .J (by decide)]
  unfold initialFlux fluxRemainder
  ring

theorem Split.Five.excess (h : D.Five μ N) (a : Params d w) (b : Params e w)
    (x : ℝ) (z : ℂ) :
    let s := inverse d w D.low
    wm d x * s.val .b x + 2*d*co x*z + (D.load d).val .P x =
      initialMass b D x + excessMass d s D x + 2*d*co x*z := by
  dsimp only
  rw [a.bare_mass b D.low_G,h.low_defect a.pos .P (by decide)]
  unfold initialMass excessMass
  ring

theorem initial_parity (b : Params e w) (D : Split) :
    Parity (-1) (initialFlux b D) ∧ Parity 1 (initialMass b D) := by
  have c := core_periodic (b.period D.low)
  have v (i : Slot) := (symmetry_state (inverse e w D.low) i).flip
  have k := symmetry_data D.low .P
  refine ⟨⟨fun x => ?_,fun x => ?_⟩,⟨c.1.add k.per,fun x => ?_⟩⟩
  · unfold initialFlux
    rw [c.2.1 x]
  · have q := b.actual_flux b D.low_G (π-x)
    have u := b.actual_flux b D.low_G x
    rw [v .current x,Slot.sign,u] at q
    simp only [fluxError,co,si,cos_pi_sub,sin_pi_sub,Complex.ofReal_neg,v .y x,Slot.sign] at q
    unfold initialFlux
    linear_combination -q
  · have q := b.bare_mass b D.low_G (π-x)
    have u := b.bare_mass b D.low_G x
    simp only [v .b x,Slot.sign] at q
    simp only [massError,wave,co,wm,si,cos_pi_sub,sin_pi_sub,Complex.ofReal_neg,
      v .z x,v .y x,Slot.sign] at q u
    unfold initialMass
    simp only [k.flip x,Row.sign]
    linear_combination u-q

end

end MovingDensity

end MigrationGeometry.Carrier

#print axioms MigrationGeometry.Carrier.MovingDensity.Split.Five.low_cost
#print axioms MigrationGeometry.Carrier.MovingDensity.Split.Five.low_defect
#print axioms MigrationGeometry.Carrier.MovingDensity.Input.frozen
#print axioms MigrationGeometry.Carrier.MovingDensity.Params.bare_mass
#print axioms MigrationGeometry.Carrier.MovingDensity.Params.actual_flux
#print axioms MigrationGeometry.Carrier.MovingDensity.Params.reference_deriv
#print axioms MigrationGeometry.Carrier.MovingDensity.initial_deriv
#print axioms MigrationGeometry.Carrier.MovingDensity.Split.Five.middle
#print axioms MigrationGeometry.Carrier.MovingDensity.Split.Five.excess
#print axioms MigrationGeometry.Carrier.MovingDensity.initial_parity
