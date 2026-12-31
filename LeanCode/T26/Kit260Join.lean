module
public import T26.Kit260
public import T26.Certificates.Kit.Kit260M0
public import T26.Certificates.Kit.Kit260M12
public import T26.Certificates.Kit.Kit260M24
public import T26.Certificates.Kit.Kit260M36
public import T26.Certificates.Kit.Kit260M48
public import T26.Certificates.Kit.Kit260M60
public import T26.Certificates.Kit.Kit260M72
@[expose] public section
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 32000
open G16
namespace Metal260
open G16.Bridge G16.Production Track260
def targets : List Toll.Target := ((((((group0 ++ group1) ++ (group2 ++ group3)) ++ ((group4 ++ group5) ++ (group6 ++ (group7 ++ group8)))) ++ (((group9 ++ group10) ++ (group11 ++ group12)) ++ ((group13 ++ group14) ++ (group15 ++ (group16 ++ group17))))) ++ ((((group18 ++ group19) ++ (group20 ++ group21)) ++ ((group22 ++ group23) ++ (group24 ++ (group25 ++ group26)))) ++ (((group27 ++ group28) ++ (group29 ++ (group30 ++ group31))) ++ ((group32 ++ group33) ++ (group34 ++ (group35 ++ group36)))))) ++ (((((group37 ++ group38) ++ (group39 ++ group40)) ++ ((group41 ++ group42) ++ (group43 ++ (group44 ++ group45)))) ++ (((group46 ++ group47) ++ (group48 ++ (group49 ++ group50))) ++ ((group51 ++ group52) ++ (group53 ++ (group54 ++ group55))))) ++ ((((group56 ++ group57) ++ (group58 ++ group59)) ++ ((group60 ++ group61) ++ (group62 ++ (group63 ++ group64)))) ++ (((group65 ++ group66) ++ (group67 ++ (group68 ++ group69))) ++ ((group70 ++ group71) ++ (group72 ++ (group73 ++ group74)))))))
def scheme : Scheme := ⟨hue,pack,track.bin,wanted targets⟩
theorem valid : scheme.Sound := ⟨ink,rules,fun r => lt_of_lt_of_le (bounded r) (by decide)⟩
structure Supply where
  book : Pane.Book
  master : G16.Box.Store
  ledger : Toll.Ledger
  stamp : ℕ → ℕ
  reg : T26.Axes.Files
  l : ℕ → ℕ → ℕ
  f : ℕ → ℕ → ℕ
  pending : Pending book ledger stamp reg l f
  sound : Sound (issue book master ledger).stock
  paid : Paid (supported reg)
  links : Toll.Target.Pass ledger 48 targets
namespace Supply
variable (s : Supply)
def wallet : X3.Stock :=
  ⟨supported s.reg,(issue s.book s.master s.ledger).stock,⟨48,targets⟩,
    s.paid,s.sound,s.links⟩
theorem reach : Sectors scheme.palette s.wallet.m s.wallet.b s.wallet.d :=
  sectors s.pending s.links
end Supply
theorem spot {α : Type} {x : α} {xs : List α} (j : ℕ) (h : j<xs.length)
    (e : xs[j]=x) : x ∈ xs := e ▸ List.getElem_mem h
theorem sub0 : group0 ⊆ targets := fun _ t => (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ t))))))
theorem sub1 : group1 ⊆ targets := fun _ t => (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ t))))))
theorem sub2 : group2 ⊆ targets := fun _ t => (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ (List.mem_append_left _ t))))))
theorem sub3 : group3 ⊆ targets := fun _ t => (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ (List.mem_append_right _ t))))))
theorem sub4 : group4 ⊆ targets := fun _ t => (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ (List.mem_append_left _ (List.mem_append_left _ t))))))
theorem sub5 : group5 ⊆ targets := fun _ t => (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ (List.mem_append_left _ (List.mem_append_right _ t))))))
theorem sub6 : group6 ⊆ targets := fun _ t => (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_left _ t))))))
theorem sub7 : group7 ⊆ targets := fun _ t => (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_left _ t)))))))
theorem sub8 : group8 ⊆ targets := fun _ t => (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ t)))))))
theorem sub9 : group9 ⊆ targets := fun _ t => (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ t))))))
theorem sub10 : group10 ⊆ targets := fun _ t => (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ t))))))
theorem sub11 : group11 ⊆ targets := fun _ t => (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ (List.mem_append_left _ (List.mem_append_right _ (List.mem_append_left _ t))))))
theorem sub12 : group12 ⊆ targets := fun _ t => (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ (List.mem_append_left _ (List.mem_append_right _ (List.mem_append_right _ t))))))
theorem sub13 : group13 ⊆ targets := fun _ t => (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_left _ (List.mem_append_left _ t))))))
theorem sub14 : group14 ⊆ targets := fun _ t => (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_left _ (List.mem_append_right _ t))))))
theorem sub15 : group15 ⊆ targets := fun _ t => (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_left _ t))))))
theorem sub16 : group16 ⊆ targets := fun _ t => (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_left _ t)))))))
theorem sub17 : group17 ⊆ targets := fun _ t => (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ t)))))))
theorem sub18 : group18 ⊆ targets := fun _ t => (List.mem_append_left _ (List.mem_append_right _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ t))))))
theorem sub19 : group19 ⊆ targets := fun _ t => (List.mem_append_left _ (List.mem_append_right _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ t))))))
theorem sub20 : group20 ⊆ targets := fun _ t => (List.mem_append_left _ (List.mem_append_right _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ (List.mem_append_left _ t))))))
theorem sub21 : group21 ⊆ targets := fun _ t => (List.mem_append_left _ (List.mem_append_right _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ (List.mem_append_right _ t))))))
theorem sub22 : group22 ⊆ targets := fun _ t => (List.mem_append_left _ (List.mem_append_right _ (List.mem_append_left _ (List.mem_append_right _ (List.mem_append_left _ (List.mem_append_left _ t))))))
theorem sub23 : group23 ⊆ targets := fun _ t => (List.mem_append_left _ (List.mem_append_right _ (List.mem_append_left _ (List.mem_append_right _ (List.mem_append_left _ (List.mem_append_right _ t))))))
theorem sub24 : group24 ⊆ targets := fun _ t => (List.mem_append_left _ (List.mem_append_right _ (List.mem_append_left _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_left _ t))))))
theorem sub25 : group25 ⊆ targets := fun _ t => (List.mem_append_left _ (List.mem_append_right _ (List.mem_append_left _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_left _ t)))))))
theorem sub26 : group26 ⊆ targets := fun _ t => (List.mem_append_left _ (List.mem_append_right _ (List.mem_append_left _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ t)))))))
theorem sub27 : group27 ⊆ targets := fun _ t => (List.mem_append_left _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ t))))))
theorem sub28 : group28 ⊆ targets := fun _ t => (List.mem_append_left _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ t))))))
theorem sub29 : group29 ⊆ targets := fun _ t => (List.mem_append_left _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_left _ (List.mem_append_right _ (List.mem_append_left _ t))))))
theorem sub30 : group30 ⊆ targets := fun _ t => (List.mem_append_left _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_left _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_left _ t)))))))
theorem sub31 : group31 ⊆ targets := fun _ t => (List.mem_append_left _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_left _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ t)))))))
theorem sub32 : group32 ⊆ targets := fun _ t => (List.mem_append_left _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_left _ (List.mem_append_left _ t))))))
theorem sub33 : group33 ⊆ targets := fun _ t => (List.mem_append_left _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_left _ (List.mem_append_right _ t))))))
theorem sub34 : group34 ⊆ targets := fun _ t => (List.mem_append_left _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_left _ t))))))
theorem sub35 : group35 ⊆ targets := fun _ t => (List.mem_append_left _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_left _ t)))))))
theorem sub36 : group36 ⊆ targets := fun _ t => (List.mem_append_left _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ t)))))))
theorem sub37 : group37 ⊆ targets := fun _ t => (List.mem_append_right _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ t))))))
theorem sub38 : group38 ⊆ targets := fun _ t => (List.mem_append_right _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ t))))))
theorem sub39 : group39 ⊆ targets := fun _ t => (List.mem_append_right _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ (List.mem_append_left _ t))))))
theorem sub40 : group40 ⊆ targets := fun _ t => (List.mem_append_right _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ (List.mem_append_right _ t))))))
theorem sub41 : group41 ⊆ targets := fun _ t => (List.mem_append_right _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ (List.mem_append_left _ (List.mem_append_left _ t))))))
theorem sub42 : group42 ⊆ targets := fun _ t => (List.mem_append_right _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ (List.mem_append_left _ (List.mem_append_right _ t))))))
theorem sub43 : group43 ⊆ targets := fun _ t => (List.mem_append_right _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_left _ t))))))
theorem sub44 : group44 ⊆ targets := fun _ t => (List.mem_append_right _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_left _ t)))))))
theorem sub45 : group45 ⊆ targets := fun _ t => (List.mem_append_right _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ t)))))))
theorem sub46 : group46 ⊆ targets := fun _ t => (List.mem_append_right _ (List.mem_append_left _ (List.mem_append_right _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ t))))))
theorem sub47 : group47 ⊆ targets := fun _ t => (List.mem_append_right _ (List.mem_append_left _ (List.mem_append_right _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ t))))))
theorem sub48 : group48 ⊆ targets := fun _ t => (List.mem_append_right _ (List.mem_append_left _ (List.mem_append_right _ (List.mem_append_left _ (List.mem_append_right _ (List.mem_append_left _ t))))))
theorem sub49 : group49 ⊆ targets := fun _ t => (List.mem_append_right _ (List.mem_append_left _ (List.mem_append_right _ (List.mem_append_left _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_left _ t)))))))
theorem sub50 : group50 ⊆ targets := fun _ t => (List.mem_append_right _ (List.mem_append_left _ (List.mem_append_right _ (List.mem_append_left _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ t)))))))
theorem sub51 : group51 ⊆ targets := fun _ t => (List.mem_append_right _ (List.mem_append_left _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_left _ (List.mem_append_left _ t))))))
theorem sub52 : group52 ⊆ targets := fun _ t => (List.mem_append_right _ (List.mem_append_left _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_left _ (List.mem_append_right _ t))))))
theorem sub53 : group53 ⊆ targets := fun _ t => (List.mem_append_right _ (List.mem_append_left _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_left _ t))))))
theorem sub54 : group54 ⊆ targets := fun _ t => (List.mem_append_right _ (List.mem_append_left _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_left _ t)))))))
theorem sub55 : group55 ⊆ targets := fun _ t => (List.mem_append_right _ (List.mem_append_left _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ t)))))))
theorem sub56 : group56 ⊆ targets := fun _ t => (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ t))))))
theorem sub57 : group57 ⊆ targets := fun _ t => (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ t))))))
theorem sub58 : group58 ⊆ targets := fun _ t => (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ (List.mem_append_left _ t))))))
theorem sub59 : group59 ⊆ targets := fun _ t => (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ (List.mem_append_right _ t))))))
theorem sub60 : group60 ⊆ targets := fun _ t => (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_left _ (List.mem_append_right _ (List.mem_append_left _ (List.mem_append_left _ t))))))
theorem sub61 : group61 ⊆ targets := fun _ t => (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_left _ (List.mem_append_right _ (List.mem_append_left _ (List.mem_append_right _ t))))))
theorem sub62 : group62 ⊆ targets := fun _ t => (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_left _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_left _ t))))))
theorem sub63 : group63 ⊆ targets := fun _ t => (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_left _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_left _ t)))))))
theorem sub64 : group64 ⊆ targets := fun _ t => (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_left _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ t)))))))
theorem sub65 : group65 ⊆ targets := fun _ t => (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ t))))))
theorem sub66 : group66 ⊆ targets := fun _ t => (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ t))))))
theorem sub67 : group67 ⊆ targets := fun _ t => (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_left _ (List.mem_append_right _ (List.mem_append_left _ t))))))
theorem sub68 : group68 ⊆ targets := fun _ t => (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_left _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_left _ t)))))))
theorem sub69 : group69 ⊆ targets := fun _ t => (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_left _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ t)))))))
theorem sub70 : group70 ⊆ targets := fun _ t => (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_left _ (List.mem_append_left _ t))))))
theorem sub71 : group71 ⊆ targets := fun _ t => (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_left _ (List.mem_append_right _ t))))))
theorem sub72 : group72 ⊆ targets := fun _ t => (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_left _ t))))))
theorem sub73 : group73 ⊆ targets := fun _ t => (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_left _ t)))))))
theorem sub74 : group74 ⊆ targets := fun _ t => (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ t)))))))
