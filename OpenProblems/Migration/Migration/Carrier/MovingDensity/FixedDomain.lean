import Mathlib.Analysis.Calculus.UniformLimitsDeriv
import Migration.Carrier.MovingDensity.CommonMass

/-! # A common closed domain for every thickness and frequency -/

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
open BoundedContinuousFunction

abbrev BC := BoundedContinuousFunction ℝ ℂ

inductive Slot where
  | y | z | zq | b | bq | r | current | source
  deriving DecidableEq, Fintype

inductive Row where
  | G | J | P
  deriving DecidableEq, Fintype

def Slot.sign : Slot → ℂ
  | .z | .bq | .current => -1
  | _ => 1

def Row.sign : Row → ℂ
  | .J => -1
  | _ => 1

abbrev Tuple (ι : Type) := ι → BC
abbrev Record := Tuple Slot
abbrev Inputs := Tuple Row

variable {ι : Type}

def coordinate (i : ι) (q : ℝ) : Tuple ι →L[ℂ] ℂ :=
  (evalCLM ℂ q).comp (ContinuousLinearMap.proj i)

def symmetry (k : ι → ℂ) : Submodule ℂ (Tuple ι) where
  carrier := {f | ∀ i, Parity (k i) (f i)}
  zero_mem' := fun i => ⟨fun _ => rfl,fun _ => (mul_zero _).symm⟩
  add_mem' {f g} a b i := by
    refine ⟨(a i).per.add (b i).per,fun x => ?_⟩
    simp only [Pi.add_apply,BoundedContinuousFunction.add_apply,(a i).flip,(b i).flip,mul_add]
  smul_mem' c f a i := by
    constructor
    · intro x
      simp only [Pi.smul_apply,BoundedContinuousFunction.smul_apply,(a i).per x]
    · intro x
      simp only [Pi.smul_apply,BoundedContinuousFunction.smul_apply,(a i).flip x,smul_eq_mul,mul_left_comm]

theorem closed_each {E : Type} [TopologicalSpace E] {P : E → ι → Prop}
    (d : ∀ i, IsClosed {x | P x i}) : IsClosed {x | ∀ i, P x i} := by
  rw [show {x | ∀ i, P x i} = ⋂ i, {x | P x i} by ext; simp]
  exact isClosed_iInter d

theorem closed_symmetry (k : ι → ℂ) : IsClosed (symmetry k : Set (Tuple ι)) := by
  change IsClosed {f : Tuple ι | ∀ i, Parity (k i) (f i)}
  apply closed_each
  intro i
  rw [show {f : Tuple ι | Parity (k i) (f i)} =
      {f | ∀ q, f i (q+2*π) = f i q} ∩ {f | ∀ q, f i (π-q) = k i * f i q} from
      Set.ext fun _ => ⟨fun h => ⟨h.per,h.flip⟩,fun h => ⟨h.1,h.2⟩⟩]
  exact (closed_each fun q => isClosed_eq (coordinate i _).continuous (coordinate i _).continuous).inter
    (closed_each fun q => isClosed_eq (coordinate i _).continuous
      (continuous_const.mul (coordinate i q).continuous))

abbrev dataSpace := symmetry Row.sign

instance : CompleteSpace (↥dataSpace) :=
  (closed_symmetry Row.sign).isComplete.completeSpace_coe

end

/-! ## A fixed Banach domain including the continuous turn quotient and the four derivative relations -/

section
open MigrationGeometry.Density
variable {u v : Phase} {μ N d x q K L : ℝ}

def jet (i j : Slot) : Submodule ℂ Record where
  carrier := {f | ∀ q, HasDerivAt (fun x => f i x) (f j q) q}
  zero_mem' := fun q => hasDerivAt_const q (0:ℂ)
  add_mem' a b := fun q => (a q).add (b q)
  smul_mem' c _ a q := (a q).const_mul c

def divided : Submodule ℂ Record where
  carrier := {f | ∀ q, f .b q=f .b 0+si q*f .r q}
  zero_mem' := fun q => by change (0:ℂ) = 0+si q*0; simp
  add_mem' {f g} a b q := by
    change f .b q+g .b q=f .b 0+g .b 0+si q*(f .r q+g .r q)
    rw [a q,b q]
    ring
  smul_mem' c f a q := by
    change c*f .b q=c*f .b 0+si q*(c*f .r q)
    rw [a q]
    ring

theorem closed_jet (i j : Slot) : IsClosed (jet i j : Set Record) := by
  apply IsSeqClosed.isClosed
  intro f g e h x
  have v := BoundedContinuousFunction.tendsto_iff_tendstoUniformly.mp (tendsto_pi_nhds.mp h j)
  exact hasDerivAt_of_tendstoUniformlyOn (f:=fun n y => f n i y) isOpen_univ
    v.tendstoUniformlyOn (Eventually.of_forall fun n q _ => e n q)
    (fun q _ => ((coordinate i q).continuous.tendsto g).comp h) (mem_univ x)

theorem closed_divided : IsClosed (divided : Set Record) := by
  change IsClosed {f : Record | ∀ q, f .b q=f .b 0+si q*f .r q}
  apply closed_each
  exact fun q => isClosed_eq (coordinate Slot.b q).continuous
    ((coordinate Slot.b 0).continuous.add (continuous_const.mul (coordinate Slot.r q).continuous))

def space := symmetry Slot.sign ⊓ divided ⊓ jet .y .z ⊓ jet .z .zq ⊓
    jet .b .bq ⊓ jet .current .source

theorem closed_space : IsClosed (space : Set Record) :=
  (((((closed_symmetry Slot.sign).inter closed_divided).inter (closed_jet _ _)).inter
    (closed_jet _ _)).inter (closed_jet _ _)).inter (closed_jet _ _)

instance : CompleteSpace (↥space) := closed_space.isComplete.completeSpace_coe

abbrev State := ↥space
abbrev Data := ↥dataSpace

theorem symmetry_state (s : State) (i : Slot) : Parity i.sign (s.val i) :=
  s.property.1.1.1.1.1 i

theorem symmetry_data (w : Data) (i : Row) : Parity i.sign (w.val i) := w.property i
theorem state_trace (s : State) (q : ℝ) : s.val .b q = s.val .b 0+si q*s.val .r q :=
  s.property.1.1.1.1.2 q

theorem dy (s : State) (q : ℝ) : HasDerivAt (s.val .y) (s.val .z q) q :=
  s.property.1.1.1.2 q
theorem dz (s : State) (q : ℝ) : HasDerivAt (s.val .z) (s.val .zq q) q :=
  s.property.1.1.2 q
theorem db (s : State) (q : ℝ) : HasDerivAt (s.val .b) (s.val .bq q) q :=
  s.property.1.2 q
theorem di (s : State) (q : ℝ) : HasDerivAt (s.val .current) (s.val .source q) q :=
  s.property.2 q

end

end MovingDensity

end MigrationGeometry.Carrier

#print axioms MigrationGeometry.Carrier.MovingDensity.closed_symmetry
#print axioms MigrationGeometry.Carrier.MovingDensity.closed_space
#print axioms MigrationGeometry.Carrier.MovingDensity.state_trace
