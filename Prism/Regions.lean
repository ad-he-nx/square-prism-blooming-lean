module

public import Prism.RegionFacts
public import Prism.PanelConnected

@[expose] public noncomputable section
namespace Prism.Oma
open Set Poly Material

theorem region_connected {h : ℝ} (hh : 0 < h) (p : Plate) :
    IsConnected (interior (region h p)) := by
  cases p with
  | b =>
    rw [regB,cap_open (show CertifiedFace root from lower_certified none)]
    exact lower_connected none
  | u i =>
    rw [regU,← (gHome i).preimage_interior,cap_open (upper_certified i),
      ← (gHome i).image_symm]
    exact (upper_connected i).image _ (gHome i).symm.continuous.continuousOn
  | l i =>
    rw [regL,← (gHome i).preimage_interior,cap_open (show CertifiedFace (L i) from lower_certified (some i)),
      ← (gHome i).image_symm]
    exact (lower_connected (some i)).image _ (gHome i).symm.continuous.continuousOn
  | e i =>
    rw [regE,interior_prod_eq,interior_Icc,interior_Icc]
    exact (isConnected_Ioo hh).prod (isConnected_Ioo (endsE (mate i)).1)
  | f i =>
    rw [regF,interior_prod_eq,interior_Icc,interior_Icc]
    exact (isConnected_Ioo (endsF i).1).prod (isConnected_Ioo hh)

end Prism.Oma
