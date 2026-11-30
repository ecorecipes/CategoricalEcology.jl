module CategoricalEcologyElicitationExt

using CategoricalEcology
using CategoricalEcology: LawvereCategory, tropical_closure
import ExpertElicitation as EE

_handles_lawvere(x) = x isa EE.ExpertDisagreementMatrix

function _as_lawvere_impl(edm::EE.ExpertDisagreementMatrix;
                          close::Bool=false,
                          name::Symbol=Symbol(:expert_disagreement_, edm.metric))
    L = LawvereCategory(edm.expert_names, edm.matrix; name=name)
    return close ? tropical_closure(L) : L
end

end # module CategoricalEcologyElicitationExt
