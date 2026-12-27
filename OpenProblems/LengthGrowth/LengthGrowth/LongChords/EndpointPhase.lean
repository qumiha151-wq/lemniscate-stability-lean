import LengthGrowth.LongChords.FrenetArclength

/-! # Convergence of the endpoint phase at moving times with bounded loss -/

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
open Planar
variable {k₁ : ℕ → ℝ} {τ m₁ : ℝ → ℝ} {ps : ∀ n,Flow T (k₁ n) M}
variable {F₁ F₂ J₁ J₂ U₁ U₂ P Q : ℕ → ℝ → ℝ → ℝ} {Y₁ Y₂ : ℝ → ℝ → ℝ}
variable {p : Flow T K M} {K₀ : ℝ}

def functional (m : ℝ) (f g : ℝ → ℝ) := total (fun x => √(m*rad f g x))

theorem continuous_total {R : ℕ → ℝ → ℝ}
    (c : ∀ n,Continuous (R n)) (u : TendstoUniformlyOn R f atTop (Icc 0 1)) :
    Tendsto (fun n => total (R n)) atTop (𝓝 (total f)) := by
  have z := u.continuousOn (Eventually.of_forall (fun n => (c n).continuousOn)).frequently
  obtain ⟨g,i,j⟩ := extend_limit z u
  have a : EqOn f g (uIcc 0 1) := by
    rw [uIcc_of_le zero_le_one]
    exact fun _ v => tendsto_nhds_unique (u.tendsto_at v) (j.tendsto_at v)
  have e : total f=total g := intervalIntegral.integral_congr a
  rw [e]
  exact prim_limit c i j (right_mem_Icc.mpr zero_le_one)

theorem functional_limit {M₁ : ℕ → ℝ} {G H : ℕ → ℝ → ℝ}
    (p : Tendsto M₁ atTop (𝓝 m)) (i : ∀ n,Continuous (G n)) (j : ∀ n,Continuous (H n))
    (a : TendstoUniformlyOn G f atTop (Icc 0 1)) (b : TendstoUniformlyOn H g atTop (Icc 0 1)) :
    Tendsto (fun n => functional (M₁ n) (G n) (H n)) atTop (𝓝 (functional m f g)) := by
  have r := a.continuousOn (Eventually.of_forall (fun n => (i n).continuousOn)).frequently
  have l := b.continuousOn (Eventually.of_forall (fun n => (j n).continuousOn)).frequently
  have c (n) : Continuous (fun x => √(M₁ n*rad (G n) (H n) x)) :=
    (continuous_const.mul ((((i n).pow 2).add ((j n).pow 2)).sqrt)).sqrt
  have d : ContinuousOn (fun x => √(m*rad f g x)) (Icc 0 1) :=
    (continuousOn_const.mul (((r.pow 2).add (l.pow 2)).sqrt)).sqrt
  apply continuous_total c
  apply uniform_test d
  intro s h t k q n v
  exact ((p.comp v).mul (pass_product a b r l h v k q).sqrt).sqrt

end Material
end Recovery

end

/-! ## The phase functional along a convergent sequence of clock times -/

section
open Complex (I)
open ActualFlow ActualFlow.ForwardImmersion
variable {c : ClosedFrenetCurve} {r a b h s t x y z u v k M K W E B D : ℝ} {e : ℂ}
namespace Recovery
variable {b c d m M x y s t a h A T ε C : ℝ} {u v f g q l Z X V B R : ℝ → ℝ}
namespace Material
open Evolution Evolution.Sequence
variable {K R₀ : ℝ} {γ : ℝ → ℂ} {z₁ : ForwardImmersion}
open Planar
variable {k₁ : ℕ → ℝ} {τ m₁ : ℝ → ℝ} {ps : ∀ n,Flow T (k₁ n) M}
variable {F₁ F₂ J₁ J₂ U₁ U₂ P Q : ℕ → ℝ → ℝ → ℝ} {Y₁ Y₂ : ℝ → ℝ → ℝ}
variable {p : Flow T K M} {K₀ : ℝ}

variable {r₁ : ℕ → ℝ} (hi : Tendsto k₁ atTop atTop)
  (co₁ : ∀ n,Coordinate (ps n) c K₀ (F₁ n) (U₁ n) (J₁ n))
  (co₂ : ∀ n,Coordinate (ps n) c K₀ (F₂ n) (U₂ n) (J₂ n))
  (enough : Frenet.price c K₀≤C)
  (i₁ : ∀ n,r₁ n∈Icc 0 1) (loss : ∀ n,(ps n).loss ((ps n).phys (r₁ n))≤D)
  (conv₁ : Converge ps F₁ C Y₁) (conv₂ : Converge ps F₂ C Y₂)
  (i : s∈Icc 0 1) (v₁ : Tendsto r₁ atTop (𝓝 s))

  (cl : Clocks ps τ m₁)
include hi co₁ co₂ enough i₁ loss conv₁ conv₂ i v₁ cl

theorem phase_continuity :
    Tendsto (fun n => functional ((ps n).mass (r₁ n)) (curve (ps n) (J₁ n) (r₁ n))
      (curve (ps n) (J₂ n) (r₁ n))) atTop (𝓝 (functional (m₁ s) (grad Y₁ s) (grad Y₂ s))) := by
  have a := bounded_samples hi co₁ enough i₁ loss
  have b := bounded_samples hi co₂ enough i₁ loss
  have h := cl.ac.continuousOn
  rw [uIcc_of_le zero_le_one] at h
  have p := (cl.masses hi).tendsto_comp (h s i)
    (tendsto_nhdsWithin_iff.mpr ⟨v₁,Eventually.of_forall i₁⟩)
  exact functional_limit p (fun n => (a.cont n).1) (fun n => (b.cont n).1)
    (at_moving_times hi co₁ enough i₁ loss conv₁ i v₁)
    (at_moving_times hi co₂ enough i₁ loss conv₂ i v₁)

end Material
end Recovery

end

/-! ## The geometric phase integral at all moving times with bounded loss -/

section
open Complex (I)
open ActualFlow ActualFlow.ForwardImmersion
variable {c : ClosedFrenetCurve} {r a b h s t x y z u v k M K W E B D : ℝ} {e : ℂ}
namespace Recovery
variable {b c d m M x y s t a h A T ε C : ℝ} {u v f g q l Z X V B R : ℝ → ℝ}
namespace Material
open Evolution Evolution.Sequence
variable {K R₀ : ℝ} {γ : ℝ → ℂ} {z₁ : ForwardImmersion}
open Planar
variable {k₁ : ℕ → ℝ} {τ m₁ : ℝ → ℝ} {ps : ∀ n,Flow T (k₁ n) M}
variable {F₁ F₂ J₁ J₂ U₁ U₂ P Q : ℕ → ℝ → ℝ → ℝ} {Y₁ Y₂ : ℝ → ℝ → ℝ}
variable {p : Flow T K M} {K₀ : ℝ}

variable {r₁ : ℕ → ℝ} (hi : Tendsto k₁ atTop atTop)
  (co₁ : ∀ n,Coordinate (ps n) c K₀ (F₁ n) (U₁ n) (J₁ n))
  (co₂ : ∀ n,Coordinate (ps n) c K₀ (F₂ n) (U₂ n) (J₂ n))
  (enough : Frenet.price c K₀≤C)
  (i₁ : ∀ n,r₁ n∈Icc 0 1) (loss : ∀ n,(ps n).loss ((ps n).phys (r₁ n))≤D)
  (conv₁ : Converge ps F₁ C Y₁) (conv₂ : Converge ps F₂ C Y₂)
  (i : s∈Icc 0 1) (v₁ : Tendsto r₁ atTop (𝓝 s))

  (cl : Clocks ps τ m₁)
include hi co₁ co₂ enough i₁ loss conv₁ conv₂ i v₁ cl


open Oscillation.Rotor
variable {G : ℕ → ℝ}
  (realize : ∀ n,∃ w z : Frenet.Axis c K₀ (scale (k₁ n)) ((ps n).mass (r₁ n)),
    w.Aligned z ∧ G n=w.geometric ∧ w.cost=(ps n).loss ((ps n).phys (r₁ n)) ∧
    curve (ps n) (J₁ n) (r₁ n)=w.stress ∧ curve (ps n) (J₂ n) (r₁ n)=z.stress)
include realize

theorem endpoint_phase :
    Tendsto (fun n => mean*G n) atTop (𝓝 (functional (m₁ s) (grad Y₁ s) (grad Y₂ s))) := by
  obtain ⟨H,b⟩ := bounded
  let L := max H (max K₀ (1/√c))
  have o : Bounds L := b L (le_max_left _ _)
  have l : K₀≤L := (le_max_left _ _).trans (le_max_right _ _)
  have k : 1/√c≤L := (le_max_right _ _).trans (le_max_right _ _)
  have pos := zero_lt_one.trans_le o.basic
  have u : Tendsto (fun n => scale (k₁ n)) atTop (𝓝 0) := by
    simpa only [scale,one_div,Pi.inv_def,Function.comp_def] using
      ((tendsto_pow_atTop (by decide : 2≠0)).comp hi).inv_tendsto_atTop
  have e : Tendsto (fun n => scale (k₁ n)*L^4*√(L*D)+(scale (k₁ n))^2*L^2)
      atTop (𝓝 0) := by
    simpa using ((u.mul_const (L^4)).mul_const (√(L*D))).add ((u.pow 2).mul_const (L^2))
  have h := phase_continuity hi co₁ co₂ enough i₁ loss conv₁ conv₂ i v₁ cl
  apply tendsto_iff_dist_tendsto_zero.mpr
  apply squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg) _ (by
    simpa only [add_zero] using e.add (tendsto_iff_dist_tendsto_zero.mp h))
  filter_upwards with n
  apply le_trans (dist_triangle _
    (functional ((ps n).mass (r₁ n)) (curve (ps n) (J₁ n) (r₁ n))
      (curve (ps n) (J₂ n) (r₁ n))) _)
  apply add_le_add_left
  obtain ⟨w,z,t,a,d,f,g⟩ := realize n
  rw [Real.dist_eq,a,f,g,functional]
  have y := w.scale
  apply (t.phase_bound o l k).trans
  exact add_le_add (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt
    (mul_le_mul_of_nonneg_left (d.trans_le (loss n)) pos.le)) (by positivity)) le_rfl

end Material
end Recovery

end

end LongChords

end LengthGrowth

#print axioms LengthGrowth.LongChords.Recovery.Material.continuous_total
#print axioms LengthGrowth.LongChords.Recovery.Material.functional_limit
#print axioms LengthGrowth.LongChords.Recovery.Material.phase_continuity
#print axioms LengthGrowth.LongChords.Recovery.Material.endpoint_phase
