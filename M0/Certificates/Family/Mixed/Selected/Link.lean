import M0.Certificates.Family.Mixed.Selected.Proof

namespace M0.Runtime.Reloc.Feature.Mixed.Selected
open Family

theorem evidence {img : Image} {src : File} {p : Selected} (ok : p.valid img src) :
    FeatureProof img src p.blocks p.masks :=
  fun {_} fixed => Chain.run ok.1 fixed ok.2

end M0.Runtime.Reloc.Feature.Mixed.Selected
