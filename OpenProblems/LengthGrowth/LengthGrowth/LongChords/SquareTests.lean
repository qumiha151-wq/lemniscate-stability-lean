import LengthGrowth.LongChords.PeriodicDensity

/-! # Dual displacement estimates and simultaneous differentiation -/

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

variable {F G : ℝ → ℝ → ℝ}

open Frenet Dissipation.Gradient Oscillation.Rotor Planar
variable {R₀ W₁ W₂ Z₁ Z₂ : ℝ → ℝ}

variable {δ U₀ : ℝ}

variable {I₀ : Set ℝ}

variable {r₀ a₀ b₀ L₀ : ℝ} {N₁ J₁ : ℝ → ℝ → ℝ}

variable {r₁ : ℝ → ℝ}

variable {E₁ : ℕ → ℝ → ℝ}

variable {U₀ : ℝ → ℝ} {𝓕 : (ℝ → ℝ) → ℝ}

theorem first_change (i : Phase.Sq P f) (j : Phase.Sq P g) (k : Phase.Sq P q) :
    Phase.pair P f q-Phase.pair P g q=Phase.pair P (fun x => f x-g x) q := by
  simp only [Phase.pair,sub_mul,intervalIntegral.integral_sub (i.prod k) (j.prod k)]

theorem rms_symm (P) (f g : ℝ → ℝ) :
    rms P (fun x => f x-g x)=rms P (fun x => g x-f x) := by
  unfold rms Phase.normSq
  simp_rw [sub_sq_comm (f _) (g _)]

theorem rms_dual (p : 0<P) (d : DenseTests P E₁) (h : Phase.Sq P f)
    (u : 0≤D) (b : ∀ n,|Phase.pair P (E₁ n) f|≤D*rms P (E₁ n)) :
    rms P f≤D := by
  by_contra! k
  have a := u.trans_lt k
  have m : D*rms P f<rms P f*rms P f := mul_lt_mul_of_pos_right k a
  obtain ⟨n,e⟩ := d.2 f h _ (div_pos (sub_pos.mpr m) (add_pos_of_nonneg_of_pos u a))
  have j : Phase.Sq P (E₁ n) := .of_cont (d.1 n).1.continuous.continuousOn
  have z := rms_pair p (sq_sub h j) h
  rw [←first_change h j h,show Phase.pair P f f=rms P f*rms P f by
    rw [←pow_two,rms_sq p];simp only [Phase.normSq,Phase.pair,pow_two]] at z
  have w : rms P (E₁ n)≤rms P f+rms P (fun x => f x-E₁ n x) := by
    rw [rms_sub p h j,←norm_embed p h,←norm_embed p j,dist_comm]
    rw [add_comm]
    simpa only [dist_zero_right] using dist_triangle (Phase.Time.embed P (E₁ n)) (Phase.Time.embed P f) 0
  have v := (lt_div_iff₀ (add_pos_of_nonneg_of_pos u a)).mp e
  linarith only [(le_abs_self _).trans z,mul_le_mul_of_nonneg_left w u,(le_abs_self _).trans (b n),v]

theorem pair_slope {Y : ℝ → ℝ → ℝ} (i : Phase.Sq P f) (j : Phase.Sq P g)
    (x : Phase.Sq P (Y s)) (y : Phase.Sq P (Y t)) :
    slope (fun r => Phase.pair P f (Y r)) s t-slope (fun r => Phase.pair P g (Y r)) s t=
      Phase.pair P (fun x => f x-g x) (fun x => Y t x-Y s x)/(t-s) := by
  rw [slope_def_field,slope_def_field,←sub_div,Phase.pair_change i y x,
    Phase.pair_change j y x,first_change i j (sq_sub y x)]

theorem slope_dist (p : 0<P) (i : Phase.Sq P f) (j : Phase.Sq P g)
    (x : Phase.Sq P (Y s)) (y : Phase.Sq P (Y t)) (a : t≠s)
    (v : rms P (fun x => Y t x-Y s x)≤D*|t-s|) :
    dist (slope (fun r => Phase.pair P f (Y r)) s t)
      (slope (fun r => Phase.pair P g (Y r)) s t)≤D*rms P (fun x => f x-g x) := by
  rw [Real.dist_eq,pair_slope i j x y,abs_div,div_le_iff₀ (abs_pos.mpr (sub_ne_zero.mpr a)),
    mul_comm D,mul_assoc]
  exact (rms_pair p (sq_sub i j) (sq_sub y x)).trans
    (mul_le_mul_of_nonneg_left v (rms_nonneg _ _))

end Balance
end Material
end Recovery

end

/-! ## Recovery of the derivative on all square integrable tests -/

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

variable {F G : ℝ → ℝ → ℝ}

open Frenet Dissipation.Gradient Oscillation.Rotor Planar
variable {R₀ W₁ W₂ Z₁ Z₂ : ℝ → ℝ}

variable {δ U₀ : ℝ}

variable {I₀ : Set ℝ}

variable {r₀ a₀ b₀ L₀ : ℝ} {N₁ J₁ : ℝ → ℝ → ℝ}

variable {r₁ : ℝ → ℝ}

variable {E₁ : ℕ → ℝ → ℝ}

def DualBound (P K : ℝ) (W : (ℝ → ℝ) → ℝ) :=
  0≤K ∧ (∀ f,Phase.Sq P f → |W f|≤K*rms P f) ∧
    ∀ f g,Phase.Sq P f → Phase.Sq P g → W f-W g=W (fun x => f x-g x)

def Reads (P : ℝ) (Y : ℝ → ℝ → ℝ) (s : ℝ) (W : (ℝ → ℝ) → ℝ) :=
  ∀ f,Phase.Sq P f → HasDerivAt (fun r => Phase.pair P f (Y r)) (W f) s

theorem read_dense (p : 0<P) (d : DenseTests P E₁) {W : (ℝ → ℝ) → ℝ}
    (x : Phase.Sq P (Y s)) (y : ∀ᶠ t in 𝓝[≠] s,Phase.Sq P (Y t))
    (a : 0≤D) (g : ∀ᶠ t in 𝓝[≠] s,rms P (fun x => Y t x-Y s x)≤D*|t-s|)
    (w : DualBound P K W)
    (l : ∀ n,HasDerivAt (fun r => Phase.pair P (E₁ n) (Y r)) (W (E₁ n)) s) :
    Reads P Y s W := by
  intro f i
  rw [hasDerivAt_iff_tendsto_slope]
  apply Metric.tendsto_nhds.mpr
  intro ε h
  let δ := ε/(D+1+K)
  have u := w.1
  have k : 0<D+1+K := by positivity
  have e : 0<δ := div_pos h k
  obtain ⟨n,t⟩ := d.2 _ i _ e
  have j : Phase.Sq P (E₁ n) := .of_cont (d.1 n).1.continuous.continuousOn
  have v : dist (W (E₁ n)) (W f)≤K*δ := by
    rw [dist_comm,Real.dist_eq,w.2.2 _ _ i j]
    exact (w.2.1 _ (sq_sub i j)).trans (mul_le_mul_of_nonneg_left t.le u)
  have c := hasDerivAt_iff_tendsto_slope.mp (l n)
  filter_upwards [y,g,self_mem_nhdsWithin,Metric.tendsto_nhds.mp c δ e] with r b q m z
  have H := (slope_dist p i j x b m q).trans (mul_le_mul_of_nonneg_left t.le a)
  apply (dist_triangle4 _ (slope (fun s => Phase.pair P (E₁ n) (Y s)) s r) (W (E₁ n)) _).trans_lt
  have o : D*δ+δ+K*δ=ε := by
    rw [show D*δ+δ+K*δ=δ*(D+1+K) by ring]
    exact div_mul_cancel₀ _ k.ne'
  exact (add_lt_add_of_lt_of_le (add_lt_add_of_le_of_lt H z) v).trans_eq o

end Balance
end Material
end Recovery

end

end LongChords

end LengthGrowth

#print axioms LengthGrowth.LongChords.Recovery.Material.Balance.first_change
#print axioms LengthGrowth.LongChords.Recovery.Material.Balance.rms_symm
#print axioms LengthGrowth.LongChords.Recovery.Material.Balance.rms_dual
#print axioms LengthGrowth.LongChords.Recovery.Material.Balance.pair_slope
#print axioms LengthGrowth.LongChords.Recovery.Material.Balance.slope_dist
#print axioms LengthGrowth.LongChords.Recovery.Material.Balance.read_dense
