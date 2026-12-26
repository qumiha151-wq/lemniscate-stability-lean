import SolitonClassification.NearMinimum.OrientedCode

/-! # Index both unit-generator families by the wave count -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000

namespace ClosedSimilarity.Limits
namespace NearMinimum

section
open Excess Excess.Local Excess.Winding Spiral
namespace Radial
variable {p : Profile} {P : ℕ → Profile} {Y W : ℝ → ℂ} {φ : ℕ → ℕ} {y u j : ℕ → ℝ}
variable {x s t a b e R M ε C q σ τ : ℝ} {v : Vector4}
variable {w : Vector4} {f r : ℕ → ℝ} {N : ℕ → ℕ} {n : ℕ}

def Fits (σ τ : ℝ) (n : ℕ) := Even n ↔ σ= -τ

theorem Sheet.fits (d : Sheet P y u j σ τ q N) : ∀ᶠ n in atTop, Fits σ τ (N n) := by
  obtain ⟨_,_,_,_,_,_,k⟩ := d.cut
  filter_upwards [d.count,k.parity] with n a b
  rw [Fits,←a]
  exact b

theorem signs (i : σ^2=1) (j : τ^2=1) (l : σ≠τ) : τ= -σ := by
  rcases sq_eq_one_iff.mp i with rfl|rfl <;> rcases sq_eq_one_iff.mp j with rfl|rfl <;>
    first | rfl | exact False.elim (l rfl) | simp

theorem spin_index {m : ℕ} (i : σ^2=1) (b : Fits σ σ n) (h : 2*m≤n) :
    2*(n/2-m+m)+1=n := by
  have k : σ≠ -σ := by
    rcases sq_eq_one_iff.mp i with rfl | rfl <;> norm_num
  have y := mt b.mp k
  rw [Nat.even_iff] at y
  omega

theorem pure_index {m : ℕ} (b : Fits σ (-σ) n) (h : 2*m≤n) :
    2*(n/2-m+m)=n := by
  have y := b.mpr (neg_neg σ).symm
  rw [Nat.even_iff] at y
  omega

def index (m n : ℕ) := n/2-m

theorem index_top (m : ℕ) : Tendsto (index m) atTop atTop := by
  apply tendsto_atTop.2
  intro k
  filter_upwards [eventually_ge_atTop (2*(k+m))] with n i
  unfold index
  omega

namespace Families
variable (g : Families) (i : σ^2=1)

/-- Only labels satisfying `Fits` are used. This total extension permits
ordinary limits at infinity even before restricting to the valid parity. -/
def model (τ : ℝ) (n : ℕ) : Profile := by
  classical
  exact if σ=τ then units g.odd.profiles i (index g.odd.offset n)
    else Mirror.act i (g.even.profiles (index g.even.offset n))

theorem model_odd (n : ℕ) :
    g.model i σ n=units g.odd.profiles i (index g.odd.offset n) := by
  simp [model]

theorem model_even (l : σ≠τ) (n : ℕ) :
    g.model i τ n=Mirror.act i (g.even.profiles (index g.even.offset n)) := by
  simp [model,l]

end Families
end Radial

end

/-! ## Both model sequences have unit generator and the sharp length limit -/

section
open Excess Excess.Local Excess.Winding Spiral
namespace Radial
variable {p : Profile} {P : ℕ → Profile} {Y W : ℝ → ℂ} {φ : ℕ → ℕ} {y u j : ℕ → ℝ}
variable {x s t a b e R M ε C q σ τ : ℝ} {v : Vector4}
variable {w : Vector4} {f r : ℕ → ℝ} {N : ℕ → ℕ} {n : ℕ}
namespace Families
variable (g : Families) (i : σ^2=1)

theorem unit (τ : ℝ) (n : ℕ) :
    (g.model i τ n).a^2+(g.model i τ n).b^2=1 := by
  by_cases l : σ=τ
  · subst τ
    rw [g.model_odd]
    exact ((g.odd.sharp i).counts _).1.unit
  rw [g.model_even i l]
  exact Mirror.unit i _ (g.even.unit _)

theorem high (τ : ℝ) : Tendsto (fun n => (g.model i τ n).A) atTop atTop := by
  by_cases l : σ=τ
  · subst τ
    simp only [g.model_odd]
    exact (g.odd.sharp i).limits.amplitude.comp (index_top _)
  simp only [g.model_even i l,Mirror.amplitude]
  exact g.even.family.large_A.comp (index_top _)

theorem sharp (τ : ℝ) :
    Tendsto (fun n => Excess.ratio (g.model i τ n)) atTop (𝓝 logCoefficient) := by
  by_cases l : σ=τ
  · subst τ
    simp only [g.model_odd]
    exact (g.odd.sharp i).length.comp (index_top _)
  simp only [g.model_even i l,Mirror.sharp]
  exact g.even.family.sharp.comp (index_top _)

theorem vanishing (τ : ℝ) : Vanishing (g.model i τ) :=
  vanishing_of_ratio (g.high i τ) (g.sharp i τ)

theorem code (j : τ^2=1) :
    ∀ᶠ n in atTop, Fits σ τ n → Code (g.model i τ n) g.height σ τ n := by
  by_cases l : σ=τ
  · subst τ
    filter_upwards [(index_top g.odd.offset).eventually (g.odd.code g.pos g.small i),
      eventually_ge_atTop (2*g.odd.offset)] with n a b k
    rw [g.model_odd]
    unfold index at a
    rwa [spin_index i k b] at a
  obtain rfl := signs i j l
  filter_upwards [(index_top g.even.offset).eventually (g.even.code g.pos g.small),
    eventually_ge_atTop (2*g.even.offset)] with n a b k
  have f := Mirror.code i a
  unfold index at f
  rw [pure_index k b,mul_one,mul_neg_one] at f
  rw [g.model_even i l]
  exact f

end Families
end Radial

end

/-! ## Geometry of the two classes in unit-generator scale -/

section
open Excess Excess.Local Excess.Winding Spiral
namespace Radial
variable {p : Profile} {P : ℕ → Profile} {Y W : ℝ → ℂ} {φ : ℕ → ℕ} {y u j : ℕ → ℝ}
variable {x s t a b e R M ε C q σ τ : ℝ} {v : Vector4}
variable {w : Vector4} {f r : ℕ → ℝ} {N : ℕ → ℕ} {n : ℕ}

def LeastPeriod (p : Profile) :=
  ∀ s : ℝ, 0<s → Function.Periodic p.X s → p.c.period≤s

structure Geometry (p : Profile) (σ τ : ℝ) (n : ℕ) : Prop where
  unit : p.a^2+p.b^2=1
  least : LeastPeriod p
  turn : p.rotation=(σ-τ)*π
  rotating : σ=τ → Canonical p σ ∧ Count p (n+1)
  pure : σ≠τ → p.a=1 ∧ p.b=0 ∧ ∀ s, p.X (-s)= -conj (p.X s)

namespace Families
variable (g : Families) (i : σ^2=1)

theorem geometry (j : τ^2=1) :
    ∀ᶠ n in atTop, Fits σ τ n → Geometry (g.model i τ n) σ τ n := by
  filter_upwards [eventually_ge_atTop (2*g.odd.offset)] with n h b
  by_cases l : σ=τ
  · subst τ
    rw [g.model_odd]
    obtain ⟨f,w,_⟩ := (g.odd.sharp i).counts (index g.odd.offset n)
    have a : 2*(index g.odd.offset n+g.odd.offset+1)=n+1 := by
      unfold index
      have k := spin_index i b h
      omega
    rw [a] at w
    exact ⟨f.unit,f.primitive.2.2.2.1,by rw [sub_self,zero_mul];exact f.primitive.2.1,
      fun _ => ⟨f,w⟩,fun y => False.elim (y rfl)⟩
  have z := signs i j l
  have m := g.unit i τ n
  rw [g.model_even i l] at m ⊢
  let p := g.even.family.p (index g.even.offset n)
  refine ⟨m,Mirror.primitive i p,?_,fun u => False.elim (l u),fun _ => ⟨?_,?_,Mirror.mirror i p⟩⟩
  · rw [Mirror.turns,z,Reflections.profiles,Pure.Branch.rotation]
    ring
  · change (1:ℝ)^4*1=1
    norm_num
  change σ*1^4*0=0
  exact mul_zero _

end Families
end Radial

end

end NearMinimum

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.NearMinimum.Radial.Sheet.fits
#print axioms ClosedSimilarity.Limits.NearMinimum.Radial.index_top
#print axioms ClosedSimilarity.Limits.NearMinimum.Radial.Families.sharp
#print axioms ClosedSimilarity.Limits.NearMinimum.Radial.Families.vanishing
#print axioms ClosedSimilarity.Limits.NearMinimum.Radial.Families.code
#print axioms ClosedSimilarity.Limits.NearMinimum.Radial.Families.geometry
