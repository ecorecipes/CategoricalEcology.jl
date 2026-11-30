module CategoricalEcologyMonitoringExt

using CategoricalEcology
import EcologicalMonitoring as EM

"""
    export_blackwell_monitoring_certificate(dest, fine::ObservationChannel,
                                            coarse::ObservationChannel,
                                            garbling::ObservationChannel)

Export an exact rational `"blackwell-monitoring-certificate/1"` directly from three
`EcologicalMonitoring.ObservationChannel`s certifying `coarse == garbling ∘ fine`.
"""
function CategoricalEcology.export_blackwell_monitoring_certificate(dest,
                                                                    fine::EM.ObservationChannel,
                                                                    coarse::EM.ObservationChannel,
                                                                    garbling::EM.ObservationChannel)
    return CategoricalEcology.export_blackwell_monitoring_certificate(dest, fine.likelihood,
                                                                      coarse.likelihood,
                                                                      garbling.likelihood)
end

end # module CategoricalEcologyMonitoringExt
