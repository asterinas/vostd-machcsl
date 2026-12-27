import M0.Boot.EntryRule
import M0.Certificates.Checks.ISA.Advance
import M0.Certificates.Family.Choices.Launch
import M0.Certificates.Family.Queries.Cost
import M0.Certificates.Family.Reuse
import M0.Certificates.Family.Settings
import M0.DeviceTree.CPU.Processor
import M0.DeviceTree.Node.ChildUtf8
import M0.DeviceTree.Node.Validated
import M0.Runtime.Geometry.PoolBoot
import M0.Runtime.Metadata.DescriptorAccess
import M0.Runtime.Metadata.DescriptorPath
import M0.Runtime.Metadata.Survey
import M0.Runtime.Necessary
import M0.Safety.Placement

/-! Generic M0 proofs. Building this module requires no ELF, DTB or search generator. -/
