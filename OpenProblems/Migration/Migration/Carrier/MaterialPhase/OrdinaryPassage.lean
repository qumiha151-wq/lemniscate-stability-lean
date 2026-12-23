import Migration.Carrier.MaterialPhase.ClosedTraces
import Migration.Carrier.Collar.ClosedReference

/-! # From the corrected chart to an ordinary flow in the original labels and physical units -/

noncomputable section
open Set Filter MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
namespace MigrationGeometry.Carrier
set_option maxHeartbeats 480000
set_option backward.isDefEq.respectTransparency false
namespace MaterialPhase

section
open Correction SlowHeat
variable {Φ : Correction.Fields} {q t u a b x : ℝ} {f g : ℝ → ℝ}
open MaterialPhase.Chart Modulation
variable {U V : ℝ → ℝ → ℝ}
variable {τ : ℝ}
open Orbit NormalFlow EvenHeat
variable {A : Correction.Setup} {v : Correction.Path} {C N κ : ℝ} {p : ℕ}
variable {ε : ℝ}
open SlowHeat.Parameters EvenHeat.Background
open Collar
variable {γ : ℝ → ℂ} {Z : ℝ → ℝ → ℂ} {S : ℝ}

def zoom (N : ℝ) (γ : ℝ → ℂ) (q : ℝ) := (N:ℂ) * γ q
def expanded (N : ℝ) (Z : ℝ → ℝ → ℂ) (t : ℝ) := zoom N (Z (t/N^4))

theorem scaled_forward (w : Forward γ Z) (n : 0<N) :
    Forward (zoom N γ) (expanded N Z) := by
  let L : Gap.Similarity := ⟨N,n,1,norm_one,0⟩
  have l (f : ℝ → ℂ) : zoom N f = L.curve f := by
    funext x
    simp [zoom,L,Gap.Similarity.curve,Gap.Similarity.point,Gap.Similarity.lin]
  have p : 0<N^4 := by positivity
  refine ⟨?_,?_,?_,?_,?_⟩
  · rw [expanded,zero_div,w.start]
  · intro t x
    exact congrArg (fun v => (N:ℂ)*v) (w.cycle (t/N^4) x)
  · exact contDiff_const.mul (w.smooth.comp (f:=fun u : ℝ × ℝ => (u.1/N^4,u.2))
      ((contDiff_fst.div_const _).prodMk contDiff_snd))
  · intro t b x
    rw [expanded,l]
    exact L.regular (w.immersed _ (div_nonneg b p.le)) x
  · intro t b x
    have d : ContDiff ℝ ∞ (fun u => Z u x) :=
      w.smooth.comp (f:=fun u => (u,x)) (contDiff_id.prodMk contDiff_const)
    let W := deriv (fun u => Z u x) (t/N^4)
    have e : HasDerivAt (fun u => expanded N Z u x) ((N⁻¹)^3 • W) t := by
      have k := ((d.differentiable (by simp) _).hasDerivAt.scomp t
        ((hasDerivAt_id' t).div_const (N^4))).const_mul (N:ℂ)
      apply k.congr_deriv
      change (N:ℂ) * ((1/N^4:ℝ) • W) = _
      rw [←Complex.real_smul,smul_smul,show N*(1/N^4) = (N⁻¹)^3 by field_simp]
    have u := w.free _ (div_nonneg b p.le) x
    rw [normalDefect,defect] at u
    rw [normalDefect,defect,e.deriv,expanded,l,L.normal,L.force]
    change inner ℝ (1 * _) ((N⁻¹)^3 • W) + (N⁻¹)^3 * _ = 0
    rw [one_mul,real_inner_smul_right,←mul_add,u,mul_zero]

end

/-! ## Recover the original angular labels before scaling the ordinary motion -/

section
open Correction SlowHeat
variable {Φ : Correction.Fields} {q t u a b x : ℝ} {f g : ℝ → ℝ}
open MaterialPhase.Chart Modulation
variable {U V : ℝ → ℝ → ℝ}
variable {τ : ℝ}
open Orbit NormalFlow EvenHeat
variable {A : Correction.Setup} {v : Correction.Path} {C N κ : ℝ} {p : ℕ}
variable {ε : ℝ}
open SlowHeat.Parameters EvenHeat.Background
open Collar
variable {γ : ℝ → ℂ} {Z : ℝ → ℝ → ℂ} {S : ℝ}

def Passage (Φ : Correction.Fields) (τ N : ℝ) (Z : ℝ → ℝ → ℂ) :=
  ∀ S : ℝ, 0<S → (∀ q, 0<(Z S q).im) →
    ∃ W, Switch Complex.I 0 (flow Φ τ) W (S/N^4)

theorem positive_bottom (s : Continuous γ) (u : ∀ q, 0<(γ q).im) :
    Gap.height Complex.I 0 < Gap.bottom Complex.I γ := by
  obtain ⟨q,_,i⟩ := (Gap.has_bottom Complex.I s).1
  rw [i]
  simpa [Gap.height] using u q

theorem Interior.ordinary (h : Interior Φ) (r : τ<0) (n : 0<N)
    (d : Shrinking (flow Φ τ) 0) :
    ∃ Z, Forward (zoom N (pos Φ τ)) Z ∧ Passage Φ τ N Z := by
  obtain ⟨W,w,c⟩ := Collar.reference d
  have e : flow Φ τ 0 = pos Φ τ ∘ angle Φ τ := funext fun a => h.flow_zero r a
  rw [e] at w
  have o : Function.Surjective (angle Φ τ) :=
    fun q => ⟨label Φ τ q,h.angle_label r q⟩
  have p (x : ℝ) : 0<deriv (angle Φ τ) x := by
    rw [(h.angle_a r x).deriv]
    exact inv_pos.mpr (mul_pos h.factor_pos (h.m_pos r.le _))
  obtain ⟨Y,y,m⟩ := w.original o (h.angle_smooth.angle r) p (h.angle_shift r)
  refine ⟨expanded N Y,scaled_forward y n,?_⟩
  intro S s a
  have b := div_pos s (pow_pos n 4)
  refine ⟨W,c _ b _ Complex.norm_I (positive_bottom
    (smooth_slice (Y:=W) (t:=S/N^4) (fun _ => w.smooth.contDiffAt)).continuous ?_)⟩
  intro q
  rw [←m,Function.comp_apply]
  have u := a (angle Φ τ q)
  rw [expanded,zoom,Complex.im_ofReal_mul] at u
  exact pos_of_mul_pos_right u n.le

end

/-! ## One angular correction produces the scaled ordinary reference and a switch criterion -/

section
open Correction SlowHeat
variable {Φ : Correction.Fields} {q t u a b x : ℝ} {f g : ℝ → ℝ}
open MaterialPhase.Chart Modulation
variable {U V : ℝ → ℝ → ℝ}
variable {τ : ℝ}
open Orbit NormalFlow EvenHeat
variable {A : Correction.Setup} {v : Correction.Path} {C N κ : ℝ} {p : ℕ}
variable {ε : ℝ}
open SlowHeat.Parameters EvenHeat.Background
open Collar
variable {γ : ℝ → ℂ} {Z : ℝ → ℝ → ℂ} {S : ℝ}

/-- The output sought from the nonlinear estimates and interior regularity.
The flux is governed by Solves and requires no separate smoothness proof. -/
structure Solution (A : Correction.Setup) (v : Correction.Path) (C : ℝ) (p : ℕ) : Prop where
  equation : Solves A v
  rates : Rates A v C p
  trace : Trace v
  quotient : ∀ t≤0, Continuous (fun q => (v t q).r)
  periodic : ∀ t<0, Function.Periodic (fun q => (v t q).B) (2*π)
  height : SmoothPast (Correction.total A v).y
  strain : SmoothPast (Correction.total A v).b

theorem Solution.regular (d : Solution A v C p) : RegularCorrection A v :=
  ⟨d.equation,d.quotient,d.periodic,d.height,d.strain,d.rates.bounded⟩

theorem reference_from_solution (F : Pulse.Family) (a : 0<κ) (b : κ≤1/10000)
    (c : 0≤C) (p : ℕ) :
    ∀ᶠ m : ℕ in atTop, Even m → ∀ A : Correction.Setup, A.F=F → A.N=m → A.κ=κ →
      A.S.m=count m → ∀ v : Correction.Path, Solution A v C p →
      ∀ᶠ τ in 𝓝[<] (0:ℝ), let Ψ := Correction.total A v
        ∃ G Z, Target F A.S m κ (Ψ.y τ) G ∧
          Forward (zoom m (pos Ψ τ)) Z ∧ Passage Ψ τ m Z := by
  have r : Tendsto (fun m : ℕ => (m:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  filter_upwards [r.eventually (weighted_safe F a c p),near_target F a b c p] with m u h
  intro e A f n k i v d
  have l : 0<(m:ℝ) := n ▸ A.window.pos
  have z := d.regular.interior (u A f n k v d.rates.toWeighted)
  have o := d.rates.end_budget d.trace d.equation
  rw [n,k] at o
  filter_upwards [eventually_mem_nhdsWithin,
    h e A f n k i v d.rates.toWeighted d.regular (d.trace.full A) o] with τ j w
  obtain ⟨G,g⟩ := w.2
  obtain ⟨Z,y,t⟩ := z.ordinary j l w.1
  exact ⟨G,Z,g,y,t⟩

end

end MaterialPhase

end MigrationGeometry.Carrier

#print axioms MigrationGeometry.Carrier.MaterialPhase.scaled_forward
#print axioms MigrationGeometry.Carrier.MaterialPhase.Interior.ordinary
#print axioms MigrationGeometry.Carrier.MaterialPhase.reference_from_solution
