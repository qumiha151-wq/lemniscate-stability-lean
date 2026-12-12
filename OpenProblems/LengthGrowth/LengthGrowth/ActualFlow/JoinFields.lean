import LengthGrowth.ActualFlow.JoinLp
import LengthGrowth.ActualFlow.JoinMain

/-! Space-time fields for the derivatives of the pasted pair. The
spatial derivative of a zero extension is never taken across the endpoint. -/

noncomputable section
open MeasureTheory Set Filter Topology
namespace LengthGrowth.RotatingFront.Rows.Join
set_option maxHeartbeats 750000
open Edge

variable {L : ℝ → ℝ} {a w : ℝ} {V : Submodule ℂ Jet}

def Reads (F : Forcing) (f : ℝ → ℝ → ℂ) : Prop :=
  ∀ᵐ t ∂half, ⇑(F t) =ᵐ[half] f t

variable {F G : Forcing} {f g : ℝ → ℝ → ℂ}

theorem Reads.add (h : Reads F f) (k : Reads G g) :
    Reads (F + G) (fun t x => f t x + g t x) := by
  filter_upwards [h,k,Lp.coeFn_add F G] with t ht kt he
  rw [he,Pi.add_apply]
  filter_upwards [ht,kt,Lp.coeFn_add (F t) (G t)] with x hx kx ha
  rw [ha,Pi.add_apply,hx,kx]

theorem Reads.mul (h : Reads F f) (c : ℂ) :
    Reads (c • F) (fun t x => c * f t x) := by
  filter_upwards [h,Lp.coeFn_smul c F] with t ht he
  rw [he,Pi.smul_apply]
  filter_upwards [ht,Lp.coeFn_smul c (F t)] with x hx ha
  rw [ha,Pi.smul_apply,hx,smul_eq_mul]

theorem Reads.reflect (h : Reads F f) (R : Reflect L) :
    Reads (R.T F) (fun t x => if x < L t then f t (L t-x) else 0) := by
  filter_upwards [R.formula F,h] with t he ht
  filter_upwards [he,mirror_eventually (L t) ht] with x hx h'
  rw [hx]
  split_ifs with ha
  · exact h' ha
  · rfl

def piece (p : Time V) (t x : ℝ) : Fin 5 → ℂ := fun j => (p t).val j x

def spaceField (R : Reflect L) (b : Localized L domain) (c : Localized L evenDomain)
    (p : Time D) (u : Time E) (i : Fin 5) : Forcing :=
  b.T i p + (-1:ℂ)^i.val • R.T (c.T i u)

theorem space_formula (R : Reflect L) (b : Localized L domain) (c : Localized L evenDomain)
    (p : Time D) (u : Time E) (i : Fin 5) :
    ∀ᵐ t ∂half, ∀ᵐ x ∂half, x < L t → spaceField R b c p u i t x =
      pastedJet (L t) x (piece p t x) (piece u t (L t-x)) i := by
  have h : Reads (b.T i p) (fun t x => cutJet (L t) x (piece p t x) i) := b.formula i p
  have k : Reads (c.T i u) (fun t y => cutJet (L t) y (piece u t y) i) := c.formula i u
  filter_upwards [h.add ((k.reflect R).mul ((-1:ℂ)^i.val))] with t ht
  filter_upwards [ht] with x hx
  intro hl
  rw [if_pos hl] at hx
  exact hx

def localRate (d : Cuts L a w) (p : Time V) (q : Time H) : Forcing :=
  d.rateOp.T (slice V 0 p) + d.win.T (restrictTime q)

theorem rate_reads (d : Cuts L a w) (p : Time V) (q : Time H) :
    Reads (localRate d p q) (fun t x =>
      (rate (L t) w x : ℂ) * piece p t x 0 + (cutoff (L t) x : ℂ) * q t x) := by
  have h : Reads (d.rateOp.T (slice V 0 p)) (fun t x =>
      (rate (L t) w x : ℂ) * piece p t x 0) := by
    filter_upwards [d.rateOp.formula (slice V 0 p),slice_ae 0 p] with t ht he
    rw [he] at ht
    exact ht
  have k : Reads (d.win.T (restrictTime q)) (fun t x => (cutoff (L t) x : ℂ) * q t x) := by
    filter_upwards [d.win.formula (restrictTime q),restrictTime_ae q] with t ht he
    rw [he] at ht
    exact ht
  exact h.add k

def timeField (R : Reflect L) (d : Cuts L a w) (c : Localized L evenDomain)
    (p : Time D) (q : Time H) (u : Time E) (v : Time H) : Forcing :=
  localRate d p q + R.T (localRate d u v + (w:ℂ) • c.T 1 u)

theorem time_formula (R : Reflect L) (d : Cuts L a w) (c : Localized L evenDomain)
    (p : Time D) (q : Time H) (u : Time E) (v : Time H) :
    ∀ᵐ t ∂half, ∀ᵐ x ∂half, x < L t → timeField R d c p q u v t x =
      pastedRate (L t) w x (piece p t x) (piece u t (L t-x)) (q t x) (v t (L t-x)) := by
  have k : Reads (c.T 1 u) (fun t y => cutJet (L t) y (piece u t y) 1) := c.formula 1 u
  have h := (rate_reads d p q).add (((rate_reads d u v).add (k.mul (w:ℂ))).reflect R)
  filter_upwards [h] with t ht
  filter_upwards [ht] with x hx
  intro hl
  rw [if_pos hl] at hx
  rw [timeField,hx,pastedRate]
  abel

end LengthGrowth.RotatingFront.Rows.Join

#print axioms LengthGrowth.RotatingFront.Rows.Join.space_formula
#print axioms LengthGrowth.RotatingFront.Rows.Join.time_formula
