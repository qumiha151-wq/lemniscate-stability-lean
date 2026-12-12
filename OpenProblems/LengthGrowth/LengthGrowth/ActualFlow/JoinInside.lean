import LengthGrowth.ActualFlow.JoinLarge
import LengthGrowth.ActualFlow.JoinSymbol
import LengthGrowth.ActualFlow.JoinAction

/-! Identify the corrected equation on the interior of the expanding
interval, with the actual half-line perturbation on the central region. -/

noncomputable section
open MeasureTheory Set Filter Topology
namespace LengthGrowth.RotatingFront.Rows.Join
set_option maxHeartbeats 750000
open Edge

variable {L : ℝ → ℝ} {a w : ℝ}

theorem error_inside (P : Patch L a w) (K : D →L[ℂ] H) (p : Time D) (u : Time E) :
    ∀ᵐ t ∂half, ∀ᵐ x ∂half, x < L t → P.error K (p,u) t x =
      residual (L t) w (-w) x (fun i => (p t).val i x) +
        residual (L t) w 0 (L t-x) (fun i => (u t).val i (L t-x)) +
          ((cutoff (L t) x - core (L t) x : ℝ) : ℂ) * K (p t) x := by
  let F := P.e.T p
  let G := P.f.T u
  let J := gapOp K P.G p
  filter_upwards [Lp.coeFn_add (F + P.R.T G) J,Lp.coeFn_add F (P.R.T G),
    P.e.formula p,P.f.formula u,P.R.formula G,gap_ae K P.G p] with t ht ha he hf hm hk
  filter_upwards [Lp.coeFn_add (F t + P.R.T G t) (J t),Lp.coeFn_add (F t) (P.R.T G t),
    he,mirror_eventually (L t) hf,hm,hk] with x hx hs hu hv hr hg
  intro hl
  change (F + P.R.T G + J) t x = _
  change F t x = _ at hu
  have hv' := hv hl
  change G t (L t-x) = _ at hv'
  change J t x = _ at hg
  rw [ht,Pi.add_apply,ha,Pi.add_apply,hx,Pi.add_apply,hs,Pi.add_apply,hu,hr,if_pos hl,hv',hg]

def interior (L : ℝ → ℝ) (w : ℝ) (K : D →L[ℂ] H) (p : Time D) (q : Time H)
    (u : Time E) (v : Time H) (t x : ℝ) : ℂ :=
  let d := fun i => (p t).val i x
  let e := fun i => (u t).val i (L t-x)
  pastedRate (L t) w x d e (q t x) (v t (L t-x)) -
    (applyJet (-w) (pastedJet (L t) x d e) + (core (L t) x : ℂ) * K (p t) x)

theorem inside (P : Patch L a w) (K : D →L[ℂ] H) (p : Time D) (q : Time H)
    (u : Time E) (v : Time H) (g : Forcing)
    (h : equation P.R P.d (farL w + K) (P.error K) p q u v = observe P.R g) :
    ∀ᵐ t ∂half, ∀ᵐ x ∂half, x < L t →
      (interior L w K p q u v t x).re = (g t x).re := by
  let b := lead P.R P.d (farL w + K) p q u v
  let e := P.error K (p,u)
  have he := observe_ae P.R (b + e)
  change observe P.R (b+e) = _ at h
  rw [h] at he
  filter_upwards [he,observe_ae P.R g,Lp.coeFn_add b e,
    lead_action P.R P.d K p q u v,error_inside P K p u] with t ht hg ht' hl he'
  filter_upwards [ht,hg,Lp.coeFn_add (b t) (e t),hl,he'] with x hx hy ha hb hc
  intro hL
  have eq := hx.symm.trans hy
  have h₁ : b t x = _ := hb hL
  have h₂ : e t x = _ := hc hL
  rw [if_pos hL,if_pos hL,ht',Pi.add_apply,ha,Pi.add_apply,h₁,h₂] at eq
  unfold interior
  dsimp only
  rw [symbol]
  exact Complex.ofReal_injective eq

end LengthGrowth.RotatingFront.Rows.Join

#print axioms LengthGrowth.RotatingFront.Rows.Join.inside
