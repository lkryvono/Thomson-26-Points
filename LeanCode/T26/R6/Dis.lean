module
public import T26.R6.Disjoint
public import T26.R6.Dis5710
public import T26.R6.Dis5730
public import T26.R6.Dis5742
public import T26.R6.Dis5753
public import T26.R6.Dis5761
public import T26.R6.Dis5767
public import T26.R6.Dis5771
public import T26.R6.Dis5774
public import T26.R6.Dis5775

@[expose] public section

namespace T26.Two
open Finset
set_option maxHeartbeats 6000000
set_option maxRecDepth 20000
theorem disjoint26 {Y : Config} (hy : minimizes Y) (hu : energy Y ≤ U) (sep : Separated Y)
    {i j k l : Label} (ij : i ≠ j) (kl : k ≠ l) (ki : k ≠ i) (kj : k ≠ j) (li : l ≠ i) (lj : l ≠ j) :
    1.155 < chord Y i j + chord Y k l := by
  by_contra! h
  unfold chord at h
  have test (a b c d : Label) (ab : a ≠ b) (cd : c ≠ d)
      (ca : c ≠ a) (cb : c ≠ b) (da : d ≠ a) (db : d ≠ b)
      (z : ‖Y a-Y b‖+‖Y c-Y d‖ ≤ 1.155) : 5775 < 10000*‖Y a-Y b‖ := by
    have hc : c ∈ ({a,b} : Finset Label)ᶜ := by simp [ca,cb]
    have hd : d ∈ ({a,b} : Finset Label)ᶜ := by simp [da,db]
    have h5690 : (5690:ℤ) < (10000:ℝ)*‖Y a-Y b‖ := by
      have u := sep a b ab
      unfold chord at u
      push_cast; linarith
    have h5710 : (5710:ℤ) < (10000:ℝ)*‖Y a-Y b‖ := by
      refine disStep hy hu sep (lo:=5690) (hi:=5710) (G:=d5710grid) d5710_res d5710_gain d5710_sc ?_ (by decide +kernel) ab cd hc hd z h5690
      intro m hm
      interval_cases m
      · exact d5710_m0
      · exact d5710_m1
      · exact d5710_m2
      · exact d5710_m3
      · exact d5710_m4
    have h5730 : (5730:ℤ) < (10000:ℝ)*‖Y a-Y b‖ := by
      refine disStep hy hu sep (lo:=5710) (hi:=5730) (G:=d5730grid) d5730_res d5730_gain d5730_sc ?_ (by decide +kernel) ab cd hc hd z h5710
      intro m hm
      interval_cases m
      · exact d5730_m0
      · exact d5730_m1
      · exact d5730_m2
      · exact d5730_m3
      · exact d5730_m4
    have h5742 : (5742:ℤ) < (10000:ℝ)*‖Y a-Y b‖ := by
      refine disStep hy hu sep (lo:=5730) (hi:=5742) (G:=d5742grid) d5742_res d5742_gain d5742_sc ?_ (by decide +kernel) ab cd hc hd z h5730
      intro m hm
      interval_cases m
      · exact d5742_m0
      · exact d5742_m1
      · exact d5742_m2
      · exact d5742_m3
      · exact d5742_m4
    have h5753 : (5753:ℤ) < (10000:ℝ)*‖Y a-Y b‖ := by
      refine disStep hy hu sep (lo:=5742) (hi:=5753) (G:=d5753grid) d5753_res d5753_gain d5753_sc ?_ (by decide +kernel) ab cd hc hd z h5742
      intro m hm
      interval_cases m
      · exact d5753_m0
      · exact d5753_m1
      · exact d5753_m2
      · exact d5753_m3
      · exact d5753_m4
    have h5761 : (5761:ℤ) < (10000:ℝ)*‖Y a-Y b‖ := by
      refine disStep hy hu sep (lo:=5753) (hi:=5761) (G:=d5761grid) d5761_res d5761_gain d5761_sc ?_ (by decide +kernel) ab cd hc hd z h5753
      intro m hm
      interval_cases m
      · exact d5761_m0
      · exact d5761_m1
      · exact d5761_m2
      · exact d5761_m3
      · exact d5761_m4
    have h5767 : (5767:ℤ) < (10000:ℝ)*‖Y a-Y b‖ := by
      refine disStep hy hu sep (lo:=5761) (hi:=5767) (G:=d5767grid) d5767_res d5767_gain d5767_sc ?_ (by decide +kernel) ab cd hc hd z h5761
      intro m hm
      interval_cases m
      · exact d5767_m0
      · exact d5767_m1
      · exact d5767_m2
      · exact d5767_m3
      · exact d5767_m4
    have h5771 : (5771:ℤ) < (10000:ℝ)*‖Y a-Y b‖ := by
      refine disStep hy hu sep (lo:=5767) (hi:=5771) (G:=d5771grid) d5771_res d5771_gain d5771_sc ?_ (by decide +kernel) ab cd hc hd z h5767
      intro m hm
      interval_cases m
      · exact d5771_m0
      · exact d5771_m1
      · exact d5771_m2
      · exact d5771_m3
      · exact d5771_m4
    have h5774 : (5774:ℤ) < (10000:ℝ)*‖Y a-Y b‖ := by
      refine disStep hy hu sep (lo:=5771) (hi:=5774) (G:=d5774grid) d5774_res d5774_gain d5774_sc ?_ (by decide +kernel) ab cd hc hd z h5771
      intro m hm
      interval_cases m
      · exact d5774_m0
      · exact d5774_m1
      · exact d5774_m2
      · exact d5774_m3
      · exact d5774_m4
    have h5775 : (5775:ℤ) < (10000:ℝ)*‖Y a-Y b‖ := by
      refine disStep hy hu sep (lo:=5774) (hi:=5775) (G:=d5775grid) d5775_res d5775_gain d5775_sc ?_ (by decide +kernel) ab cd hc hd z h5774
      intro m hm
      interval_cases m
      · exact d5775_m0
      · exact d5775_m1
      · exact d5775_m2
      · exact d5775_m3
      · exact d5775_m4
    push_cast at h5775
    exact h5775
  linarith [test i j k l ij kl ki kj li lj h, test k l i j kl ij ki.symm li.symm kj.symm lj.symm (by linarith)]
end T26.Two
