import Migration.Carrier.WaveFlow.SignedRemainder

/-! # Exact nonlinear fields of the two-scale approximation -/

noncomputable section
open Set Filter MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
namespace MigrationGeometry.Carrier
set_option maxHeartbeats 480000
set_option backward.isDefEq.respectTransparency false
namespace WaveFlow

section
open Frequency
open scoped BoundedContinuousFunction
variable {m n : ℤ} {j k : ℕ} {a b c x y z t s r : ℝ}
variable {f g : Line} {u v : Waves}
namespace Slow
open Auxiliary

structure Patch where
  A : Pattern
  D : ℝ → ℝ
  β : ℝ → ℝ
  U : Pattern.Args → Correction
  K : Set ℝ
  δ : ℝ
  run : Run A D β U K δ

namespace Patch
variable (S : Patch) {l h q : ℝ}

def amp (l q : ℝ) := l*S.D q
def data (l q : ℝ) := packet S.A S.D S.β (l,q)
def correction (l q : ℝ) := change S.U S.D S.β (l,q)

theorem valid (hl : |l|≤S.δ) (hq : q∈S.K) : S.A.Regular (S.amp l q) :=
  (S.run.good l hl q hq).profile

theorem solves (hl : |l|≤S.δ) (hq : q∈S.K) : Solves (S.data l q) (S.correction l q) :=
  S.run.solves hl hq

def baseField (F : ℝ → Waves) : Field := fun z => F (S.amp z.1 z.2.2)

def linearField (F : Input → Correction → Waves) : Field :=
  fun z => F (S.data z.1 z.2.2) (S.correction z.1 z.2.2)

theorem base_small {F : ℝ → Waves} (zero : F 0 = 0)
    (d : ∀ a, S.A.Regular a → ContDiffAt ℝ ω F a) : Small S.K S.δ (S.baseField F) := by
  refine ⟨fun l hl h _ q hq => ?_,fun _ _ => by simp [baseField,amp,zero]⟩
  exact (d _ (S.valid hl hq)).of_le (by simp : ∞ ≤ (ω:ℕ∞ω)) |>.comp (l,h,q)
    (f:=fun z : Point => S.amp z.1 z.2.2)
    (contDiff_fst.mul (S.run.d.comp contDiff_snd.snd)).contDiffAt

theorem linear_small {F : Input → Correction → Waves} (zero : F 0 0 = 0)
    (d : ContDiff ℝ ∞ (fun w : Input × Correction => F w.1 w.2)) :
    Small S.K S.δ (S.linearField F) := by
  refine ⟨fun l hl h _ q hq => ?_,fun h q => ?_⟩
  · have a := S.run.smooth hl hq
    have b := d.contDiffAt.comp (l,q) (a.2.prodMk a.1)
    exact b.comp (l,h,q) (f:=fun z : Point => (z.1,z.2.2))
      (contDiffAt_fst.prodMk contDiffAt_snd.snd)
  · rw [linearField,data,correction,(S.run.at_zero q).1,(S.run.at_zero q).2,zero]

def corrected (F : ℝ → Waves) (G : Input → Correction → Waves) : Field :=
  fun z => S.baseField F z + z.2.1 • S.linearField G z

theorem corrected_small {F : ℝ → Waves} {G : Input → Correction → Waves}
    (a : Small S.K S.δ (S.baseField F)) (b : Small S.K S.δ (S.linearField G)) :
    Small S.K S.δ (S.corrected F G) :=
  a.add (b.scale contDiff_snd.fst)

def Y := S.corrected S.A.main (fun _ u => height u)
def X := S.corrected (px S.A.H) (fun _ u => fx u)
def XX := S.corrected (pxx S.A.H) (fun _ u => fxx u)
def V := S.corrected S.A.rho dv
def W := S.corrected (vx S.A.H) dw

theorem Y_small : Small S.K S.δ S.Y :=
  S.corrected_small (S.base_small (by simp [Pattern.main,pulse]) (fun _ d => d.2.1))
    (S.linear_small (by simp [height]) (Law.heat.run.contDiff.comp contDiff_snd.fst))

theorem X_small : Small S.K S.δ S.X :=
  S.corrected_small (S.base_small (by simp [px]) (fun _ d => d.2.2.1))
    (S.linear_small (by simp [fx])
      ((Law.heat.lift 1 (by decide)).contDiff.comp contDiff_snd.fst))

theorem XX_small : Small S.K S.δ S.XX :=
  S.corrected_small (S.base_small (by simp [pxx]) (fun _ d => d.2.2.2.1))
    (S.linear_small (by simp [fxx])
      ((Law.heat.lift 2 le_rfl).contDiff.comp contDiff_snd.fst))

theorem V_small : Small S.K S.δ S.V :=
  S.corrected_small (S.base_small (by simp [Pattern.rho,fraction]) (fun _ d => d.2.2.2.2.1))
    (S.linear_small (by simp [dv])
      ((density.contDiff.comp contDiff_snd.snd.fst).sub (Law.reverse.run.contDiff.comp
        ((contDiff_apply ℝ Waves 8).comp contDiff_fst))))

theorem W_small : Small S.K S.δ S.W :=
  S.corrected_small (S.base_small (by simp [vx]) (fun _ d => d.2.2.2.2.2.1))
    (S.linear_small (by simp [dw])
      ((gradient.contDiff.comp contDiff_snd.snd.fst).sub
        ((Law.reverse.lift 1 (by decide)).contDiff.comp
          ((contDiff_apply ℝ Waves 8).comp contDiff_fst))))

end Patch
end Slow

end

/-! ## The exact nonlinear ratio on a uniform amplitude window -/

section
open Frequency
open scoped BoundedContinuousFunction
variable {m n : ℤ} {j k : ℕ} {a b c x y z t s r : ℝ}
variable {f g : Line} {u v : Waves}
namespace Slow
open Auxiliary
namespace Patch
variable (S : Patch) {l h q : ℝ}

def drift (F : Field) : Field := fun z => ds F z + S.β z.2.2 • F z

/-- Normalized total slope, its fast derivative and normalized total curvature. -/
def slope : Field := fun z => S.X z + z.2.1 • S.drift S.Y z
def slopeX : Field := fun z => S.XX z + z.2.1 • S.drift S.X z
def bend : Field := fun z => S.slopeX z + z.2.1 • S.drift S.slope z

theorem drift_small {F : Field} (a : Small S.K S.δ F) : Small S.K S.δ (S.drift F) :=
  a.sdiff.add (a.scale (S.run.b.comp contDiff_snd.snd))

theorem slope_small : Small S.K S.δ S.slope :=
  S.X_small.add ((S.drift_small S.Y_small).scale contDiff_snd.fst)

theorem slopeX_small : Small S.K S.δ S.slopeX :=
  S.XX_small.add ((S.drift_small S.X_small).scale contDiff_snd.fst)

theorem bend_small : Small S.K S.δ S.bend :=
  S.slopeX_small.add ((S.drift_small S.slope_small).scale contDiff_snd.fst)

structure Ratio (d : Field) (ε : ℝ) : Prop where
  pos : 0 < ε
  le : ε ≤ S.δ
  small : Small S.K ε d
  equation : ∀ l : ℝ, |l|≤ε → ∀ h : ℝ, |h|≤1 → ∀ q ∈ S.K,
    d (l,h,q) = divisor (S.slope (l,h,q)) (S.V (l,h,q)) (d (l,h,q))

theorem construct_ratio : ∃ d ε, S.Ratio d ε := by
  let F := fun z => (S.slope z,S.V z)
  obtain ⟨D,C,_,e,m⟩ := ratio
  have z (h q : ℝ) : F (0,h,q) = 0 := by
    simp [F,S.slope_small.zero,S.V_small.zero]
  let R := fun y : Waves × Waves => ContDiffAt ℝ ω D y ∧ D y = divisor y.1 y.2 (D y)
  have g : ∀ᶠ y in 𝓝 (0:Waves × Waves), R y := m.mono fun _ a => ⟨a.1,a.2.1⟩
  have b : ∀ x ∈ Icc (-1:ℝ) 1 ×ˢ S.K, ∀ᶠ y in 𝓝 ((0:ℝ),x), R (F y) := by
    rintro ⟨h,q⟩ ⟨hh,hq⟩
    have lz : |(0:ℝ)|≤S.δ := by simpa using S.run.pos.le
    have c : ContinuousAt F (0,h,q) :=
      ((S.slope_small.smooth 0 lz h (abs_le.mpr hh) q hq).prodMk
        (S.V_small.smooth 0 lz h (abs_le.mpr hh) q hq)).continuousAt
    apply c.eventually (p:=R)
    rw [z]
    exact g
  obtain ⟨a,i,u⟩ := uniform_window (isCompact_Icc.prod S.run.compact) (P:=R ∘ F) b
  refine ⟨D ∘ F,min a S.δ,lt_min i S.run.pos,min_le_right ..,⟨?_,?_⟩,?_⟩
  · intro l hl h hh q hq
    have j := hl.trans (min_le_right ..)
    have d := (u l (hl.trans (min_le_left ..)) (h,q) ⟨abs_le.mp hh,hq⟩).1
    exact (d.of_le (by simp)).comp (l,h,q) ((S.slope_small.smooth l j h hh q hq).prodMk
      (S.V_small.smooth l j h hh q hq))
  · intro h q
    rw [Function.comp_apply,z,e]
  · exact fun l hl h hh q hq => (u l (hl.trans (min_le_left ..)) (h,q) ⟨abs_le.mp hh,hq⟩).2

end Patch
end Slow

end

/-! ## Wave-space formulas for the full vertical residual and density current -/

section
open Frequency
open scoped BoundedContinuousFunction
variable {m n : ℤ} {j k : ℕ} {a b c x y z t s r : ℝ}
variable {f g : Line} {u v : Waves}
namespace Slow
open Auxiliary
namespace Patch
variable (S : Patch) {l h q : ℝ}

def square (d F : Field) : Field := fun z => plusOne (d z) (plusOne (d z) (F z))

def strain (d : Field) : Field := fun z => d z + (1/2:ℝ) • times (d z) (d z)

def speed : Field := fun z =>
  -square (S.baseField S.A.d) (S.baseField (pxx S.A.H)) z -
    z.2.1 • S.linearField (fun _ u => fxx u + u.1) z

def vertical (d : Field) : Field := fun z =>
  S.speed z + square d S.bend z -
    (2*z.2.1*S.β z.2.2) • times (strain d z) (S.slope z) + z.2.1^2 • S.Y z

def current (d : Field) : Field := fun z =>
  square d S.W z - (2:ℝ) • plusOne (d z)
    (square d (fun y => times (S.slope y) (S.slopeX y)) z) +
    z.2.1 • plusOne (S.V z) (massJet S.β (strain d) z)

variable {ε : ℝ} {d F : Field} {K : Set ℝ}

theorem square_small (a : Small K ε d) (b : Small K ε F) : Small K ε (square d F) :=
  a.plus (a.plus b)

theorem strain_small (a : Small K ε d) : Small K ε (strain d) :=
  a.add ((a.mul a).scale contDiff_const)

theorem speed_small : Small S.K S.δ S.speed := by
  have i := S.base_small S.A.zero (fun _ a => a.2.2.2.2.2.2.1)
  have j := S.base_small (F:=pxx S.A.H) (by simp [pxx]) (fun _ a => a.2.2.2.1)
  have w := S.linear_small (F:=fun _ u => fxx u + u.1) (by simp [fxx])
    ((((Law.heat.lift 2 le_rfl).contDiff.comp contDiff_snd.fst)).add contDiff_snd.fst)
  refine ⟨fun l hl h hh q hq =>
    ((square_small i j).smooth l hl h hh q hq).neg.sub
      ((w.scale contDiff_snd.fst).smooth l hl h hh q hq),?_⟩
  intro h q
  rw [speed,(square_small i j).zero,w.zero,neg_zero,smul_zero,sub_zero]

namespace Ratio
variable {S}

theorem vertical_small (p : S.Ratio d ε) : Small S.K ε (S.vertical d) :=
  (((S.speed_small.restrict p.le).add (square_small p.small (S.bend_small.restrict p.le))).sub
    (((strain_small p.small).mul (S.slope_small.restrict p.le)).scale
      ((contDiff_const.mul contDiff_snd.fst).mul (S.run.b.comp contDiff_snd.snd)))).add
        ((S.Y_small.restrict p.le).scale (contDiff_snd.fst.pow 2))

theorem current_small (p : S.Ratio d ε) : Small S.K ε (S.current d) := by
  have a := (S.slope_small.mul S.slopeX_small).restrict p.le
  have b := (S.V_small.restrict p.le).plus ((strain_small p.small).massJet_smooth S.run.b)
  exact ((square_small p.small (S.W_small.restrict p.le)).sub
    ((p.small.plus (square_small p.small a)).scale contDiff_const)).add
      (b.scale contDiff_snd.fst)

end Ratio
end Patch
end Slow

end

end WaveFlow

end MigrationGeometry.Carrier

#print axioms MigrationGeometry.Carrier.WaveFlow.Slow.Patch.Y_small
#print axioms MigrationGeometry.Carrier.WaveFlow.Slow.Patch.V_small
#print axioms MigrationGeometry.Carrier.WaveFlow.Slow.Patch.W_small
#print axioms MigrationGeometry.Carrier.WaveFlow.Slow.Patch.construct_ratio
#print axioms MigrationGeometry.Carrier.WaveFlow.Slow.Patch.Ratio.vertical_small
#print axioms MigrationGeometry.Carrier.WaveFlow.Slow.Patch.Ratio.current_small
