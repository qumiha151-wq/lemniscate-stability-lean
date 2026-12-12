import LengthGrowth.ActualFlow.SeedMain
import LengthGrowth.ActualFlow.ReadDomain

/-! A single reference front and arbitrarily small positive time weights.
All large lengths admit a common scaled ball of loads containing the actual
residual. The two-mode response and length map are fixed on this ball. -/

noncomputable section
open MeasureTheory Set Filter Topology
namespace LengthGrowth.RotatingFront.Rows.Join
set_option maxHeartbeats 750000
open Quarter Matching
open Edge Corrector

variable {a : Profile} {R η C K ρ M N : ℝ} {k w v : ℝ → ℝ}
variable {D J F T : ℝ}


structure ReadFamily (a : Profile) (R D η K M N J ρ F T : ℝ) where
  init : FirstCorrection a R η K M N ρ J F T
  domain : ReadDomain a R D η K M N J ρ (truncated a R)
  inside : readBall a R D η K M N J ρ init.g

theorem read_family :
    ∃ a : Profile, Matching.Front a ∧ 0 < a.w ∧ a.w < 1/8 ∧
      B a.k = 0 ∧ a.k 0 = 0 ∧ deriv (deriv a.k) 0 = 0 ∧
      ∀ ε : ℝ, 0 < ε → ∃ D η K M N J ρ F T : ℝ, 0 < η ∧ η < ε ∧ η < a.w/256 ∧
        η < 1/8 ∧ 0 < D ∧ 0 < K ∧ 0 ≤ M ∧ 0 ≤ N ∧ 0 ≤ J ∧ 0 < ρ ∧ 0 < F ∧ 0 < T ∧
        0 < readRadius D a.w η K M N J ρ ∧
        ∀ᶠ R : ℝ in atTop, 2 ≤ R ∧ Nonempty (ReadFamily a R D η K M N J ρ F T) := by
  obtain ⟨a,ha,hw,hw',he,h₀,h₂,hi⟩ := first_correction
  obtain ⟨D,hD,hd⟩ := end_ready ha hw
  refine ⟨a,ha,hw,hw',he,h₀,h₂,fun ε hε => ?_⟩
  obtain ⟨η,K,M,N,ρ,J,F,T,hp,hu,hω,hη,hK,hM,hN,hρ,hJ,hF,hT,ht⟩ := hi ε hε
  have hr := readRadius_pos hD hw hp hK hM hN hρ J
  refine ⟨D,η,K,M,N,J,ρ,F,T,hp,hu,hω,hη,hD,hK,hM,hN,hJ,hρ,hF,hT,hr,?_⟩
  filter_upwards [hd,ht,seed_small hF hr,base_small ha hr] with R H hx hg hb
  obtain ⟨hR,⟨s⟩⟩ := hx
  have hu' : readRadius D a.w η K M N J ρ / (2*R) ≤ readRadius D a.w η K M N J ρ / 2 :=
    div_le_div_of_nonneg_left hr.le (by norm_num) (by linarith)
  exact ⟨hR,⟨⟨s,⟨H,hp,hη.le,hK,hM,hN,hρ,hb.trans hu'⟩,(hg _ s.size).trans hu'⟩⟩⟩

namespace ReadFamily

variable (S : ReadFamily a R D η K M N J ρ F T)

def u (g : Forcing) := S.init.P.path g 0
def ux (g : Forcing) := S.init.P.path g 1
def amount (g : Forcing) := readAmount R K M N S.init.C (truncated a R) g
def offset (g : Forcing) := lengthOffset a R (S.u g)
def speed (g : Forcing) := selectedRate a R (S.u g)

theorem path {g : Forcing} (hg : readBall a R D η K M N J ρ g) :
    EndPath a R η (S.amount g) (S.u g) (S.ux g) :=
  S.domain.endPath S.init.P S.init.modes S.init.center hg

theorem nonneg (g : Forcing) : 0 ≤ S.amount g :=
  (S.domain.bounds S.init.modes).nonneg S.domain.cost _ _ _

theorem enters {g : Forcing} (hg : readBall a R D η K M N J ρ g) :
    Real.sqrt R * S.amount g ≤ endRadius D a.w η :=
  S.domain.enters S.init.center hg

theorem data {g : Forcing} (hg : readBall a R D η K M N J ρ g) :
    LengthData a R D (S.u g) (S.ux g) :=
  (S.path hg).data S.domain.ready S.domain.weight (S.nonneg _) (S.enters hg)

theorem law {g : Forcing} (hg : readBall a R D η K M N J ρ g) :
    LengthLaw a R (S.u g) (S.offset g) :=
  (S.domain.ready.select (S.data hg)).1

theorem unique {g : Forcing} (hg : readBall a R D η K M N J ρ g)
    {b : ℝ → ℝ} (hb : LengthLaw a R (S.u g) b) : b = S.offset g :=
  (S.domain.ready.select (S.data hg)).2 b hb

end ReadFamily

end LengthGrowth.RotatingFront.Rows.Join

#print axioms LengthGrowth.RotatingFront.Rows.Join.read_family
#print axioms LengthGrowth.RotatingFront.Rows.Join.ReadFamily.law
#print axioms LengthGrowth.RotatingFront.Rows.Join.ReadFamily.unique
