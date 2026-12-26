import SolitonClassification.NearMinimum.InteriorDecay
import SolitonClassification.Limits.CompactFamily
import SolitonClassification.Limits.SlowCompact
import SolitonClassification.Limits.DerivativeLimit

/-! # Compactness and derivative passage on moving intervals -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000

namespace ClosedSimilarity.Limits
namespace NearMinimum

section
namespace Windows
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {a b s t C : ℝ} {f : ℝ → E} {F : ℕ → ℝ → E} {A B : ℕ → ℝ} {φ : ℕ → ℕ}

def clip (a b t : ℝ) := max a (min b t)

theorem clip_mem (i : a≤b) (t : ℝ) : clip a b t∈Icc a b :=
  ⟨le_max_left _ _,max_le i (min_le_left _ _)⟩

theorem clip_id (i : t∈Icc a b) : clip a b t=t := by
  rw [clip,min_eq_right i.2,max_eq_right i.1]

theorem clip_lip (a b s t : ℝ) : dist (clip a b s) (clip a b t)≤dist s t := by
  rw [Real.dist_eq,Real.dist_eq,clip,clip,abs_le]
  have k := le_abs_self (s-t)
  have l := neg_le_abs (s-t)
  simp only [max_def,min_def]
  split_ifs <;> constructor <;> linarith

structure Regular (f : ℝ → E) (a b C : ℝ) : Prop where
  order : a≤b
  bound : ∀ t∈Icc a b, ‖f t‖≤C
  derivative : ∀ t∈Icc a b, ∃ v, HasDerivAt f v t ∧ ‖v‖≤C

theorem Regular.lip (h : Regular f a b C) (s t : ℝ) :
    dist (f (clip a b s)) (f (clip a b t))≤C*dist s t := by
  have i := clip_mem h.order s
  have j := clip_mem h.order t
  have p := (norm_nonneg _).trans (h.bound _ i)
  rw [dist_eq_norm_sub]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (clip_lip a b s t) p)
  rw [dist_eq_norm_sub]
  apply (convex_Icc a b).norm_image_sub_le_of_norm_hasDerivWithin_le
    (f':=deriv f) _ _ j i
  · intro x g
    obtain ⟨_,k,_⟩ := h.derivative x g
    rw [k.deriv]
    exact k.hasDerivWithinAt
  intro x g
  obtain ⟨_,k,l⟩ := h.derivative x g
  rwa [k.deriv]

end Windows

end

/-! ## Compact extraction without a common finite time domain -/

section
namespace Windows
variable {E : Type} [NormedAddCommGroup E]
variable {a b s t C : ℝ} {f : ℝ → E} {F : ℕ → ℝ → E} {A B : ℕ → ℝ} {φ : ℕ → ℕ}

def Limit (F : ℕ → ℝ → E) (A B : ℕ → ℝ) (f : ℝ → E) :=
  ∀ t, Tendsto (fun p : ℕ × ℝ => F p.1 (clip (A p.1) (B p.1) p.2)) (focus t) (𝓝 (f t))

def Inside (A B : ℕ → ℝ) (t : ℝ) :=
  ∀ᶠ p in focus t, p.2∈Icc (A p.1) (B p.1)

theorem extract [NormedSpace ℝ E] [ProperSpace E] (p : 0<C)
    (e : ∀ᶠ n in atTop, Regular (F n) (A n) (B n) C) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ f, Limit (F ∘ φ) (A ∘ φ) (B ∘ φ) f := by
  obtain ⟨N,h⟩ := e.exists_forall_of_atTop
  let j := fun n => n+N
  have m (n : ℕ) := h (j n) (Nat.le_add_left _ _)
  let g := fun n t => F (j n) (clip (A (j n)) (B (j n)) t)
  obtain ⟨φ,i,f,l⟩ := compact_family (f:=g) p
    (fun n t => (m n).bound _ (clip_mem (m n).order t)) (fun n => (m n).lip)
  have k : StrictMono j := fun _ _ b => Nat.add_lt_add_right b _
  exact ⟨_,k.comp i,f,l⟩

namespace Limit
variable (l : Limit F A B f)
include l

theorem cont : Continuous f := continuous_of_focus l
theorem sub (i : Tendsto φ atTop atTop) : Limit (F ∘ φ) (A ∘ φ) (B ∘ φ) f :=
  fun t => (l t).comp ((i.comp tendsto_fst).prodMk tendsto_snd)

theorem moving {x : ℕ → ℝ} (w : Tendsto x atTop (𝓝 t))
    (h : ∀ᶠ n in atTop, x n∈Icc (A n) (B n)) :
    Tendsto (fun n => F n (x n)) atTop (𝓝 (f t)) := by
  refine ((l t).comp (tendsto_id.prodMk w)).congr' ?_
  filter_upwards [h] with n i
  exact congrArg _ (clip_id i)

theorem interior (i : Inside A B t) :
    Tendsto (fun p : ℕ × ℝ => F p.1 p.2) (focus t) (𝓝 (f t)) :=
  (l t).congr' (i.mono fun _ j => congrArg _ (clip_id j))

end Limit
end Windows

end

/-! ## Pass the local derivative law through expanding intervals -/

section
namespace Windows
variable {E : Type} [NormedAddCommGroup E]
variable {a b s t C : ℝ} {f : ℝ → E} {F : ℕ → ℝ → E} {A B : ℕ → ℝ} {φ : ℕ → ℕ}

theorem inside_right (h : Tendsto B atTop atTop) (p : 0<t) :
    Inside (fun _ => 0) B t := by
  have k : Tendsto (fun p : ℕ × ℝ => p.2) (focus t) (𝓝 t) := tendsto_snd
  have a : Tendsto (fun p : ℕ × ℝ => B p.1) (focus t) atTop := h.comp tendsto_fst
  filter_upwards [k.eventually_const_lt p,k.eventually_lt_const (lt_add_one t),
    a.eventually (eventually_ge_atTop (t+1))] with w l m b
  exact ⟨l.le,m.le.trans b⟩

theorem inside_left (h : Tendsto B atTop atTop) (p : t<0) :
    Inside (fun n => -B n) (fun _ => 0) t := by
  have k : Tendsto (fun p : ℕ × ℝ => p.2) (focus t) (𝓝 t) := tendsto_snd
  have a : Tendsto (fun p : ℕ × ℝ => B p.1) (focus t) atTop := h.comp tendsto_fst
  filter_upwards [k.eventually_lt_const p,k.eventually_const_lt (sub_one_lt t),
    a.eventually (eventually_ge_atTop (1-t))] with w l m b
  exact ⟨by linarith only [m,b],l.le⟩

theorem pass {G : ℕ → ℝ → ℝ} {g : ℝ → ℝ} {D : ℕ × ℝ → ℝ} {v : ℝ}
    (h : Limit G A B g) (i : Inside A B t)
    (e : ∀ᶠ p in focus t, HasDerivAt (G p.1) (D p) p.2)
    (d : Tendsto D (focus t) (𝓝 v)) : HasDerivAt g v t := by
  let z := fun n s => G n (clip (A n) (B n) s)
  have p (s : ℝ) : Tendsto (fun n => (z n s:ℂ)) atTop (𝓝 (g s:ℂ)) :=
    ((h s).comp (at_focus s)).ofReal
  have k : ∀ᶠ p : ℕ × ℝ in focus t, HasDerivAt (fun s => (z p.1 s:ℂ)) (D p:ℂ) p.2 := by
    obtain ⟨P,a,Q,b,c⟩ := eventually_prod_iff.mp i
    filter_upwards [e,tendsto_fst.eventually a,
      tendsto_snd.eventually (eventually_eventually_nhds.mpr b)] with p j l m
    apply j.ofReal_comp.congr_of_eventuallyEq
    filter_upwards [m] with x u
    simp only [z,clip_id (c l u)]
  have a := derivative_limit p k d.ofReal
  exact Complex.reCLM.hasFDerivAt.comp_hasDerivAt t a

end Windows

end

/-! ## Translation and vector derivative passage on moving intervals -/

section
namespace Windows
variable {E : Type} [NormedAddCommGroup E]
variable {a b s t C : ℝ} {f : ℝ → E} {F : ℕ → ℝ → E} {A B : ℕ → ℝ} {φ : ℕ → ℕ}
theorem Regular.shift [NormedSpace ℝ E] (h : Regular f 0 b C) :
    Regular (fun x => f (b+x)) (-b) 0 C := by
  have z {x} (j : x∈Icc (-b) 0) : b+x∈Icc 0 b :=
    ⟨by linarith only [j.1],by linarith only [j.2]⟩
  refine ⟨neg_nonpos.mpr h.order,fun _ i => h.bound _ (z i),?_⟩
  intro x i
  obtain ⟨v,k,g⟩ := h.derivative _ (z i)
  exact ⟨v,((k.scomp x ((hasDerivAt_id' x).const_add b))).congr_deriv (one_smul _ _),g⟩

open Excess Spiral
variable {X : ℕ → ℝ → Vector4} {x : ℝ → Vector4} {v : Vector4}

theorem Limit.proj (h : Limit X A B x) (i : Fin 4) :
    Limit (fun n t => X n t i) A B (fun t => x t i) :=
  fun t => tendsto_pi_nhds.mp (h t) i

theorem Limit.pass {D : ℕ × ℝ → Vector4}
    (h : Limit X A B x) (i : Inside A B t)
    (e : ∀ᶠ p in focus t, HasDerivAt (X p.1) (D p) p.2)
    (d : Tendsto D (focus t) (𝓝 v)) : HasDerivAt x v t := by
  apply hasDerivAt_pi.mpr
  intro j
  exact Windows.pass (h.proj j) i (e.mono fun _ k => hasDerivAt_pi.mp k j)
    (tendsto_pi_nhds.mp d j)

end Windows

end

end NearMinimum

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.NearMinimum.Windows.Regular.lip
#print axioms ClosedSimilarity.Limits.NearMinimum.Windows.extract
#print axioms ClosedSimilarity.Limits.NearMinimum.Windows.Limit.interior
#print axioms ClosedSimilarity.Limits.NearMinimum.Windows.pass
#print axioms ClosedSimilarity.Limits.NearMinimum.Windows.inside_left
#print axioms ClosedSimilarity.Limits.NearMinimum.Windows.inside_right
#print axioms ClosedSimilarity.Limits.NearMinimum.Windows.Limit.pass
