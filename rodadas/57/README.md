# Rodada 57 · Quantas folhas bastam em um pivô puro

O alvo de Sumner é provar que toda árvore orientada com $n\ge2$ vértices ocorre em todo torneio de ordem pelo menos $2n-2$. Para as 70 árvores que faltavam do catálogo de 72 da rodada 53, calculamos um limiar em cada um dos 994 pivôs puros. Em uma fonte antiga, as folhas novas apontam para o pivô. Em um sumidouro antigo, as folhas novas recebem setas do pivô. Com $t$ folhas, a ordem certificada é $30+2t$. [Catálogo original](../53/records.jsonl) · [Pivôs, graus e limites por linha](thresholds.csv)

O lema geral parte de qualquer núcleo de ordem $m$ já certificado em $2m-2$. O pivô e os seus $d$ vizinhos antigos ficam fora da vizinhança destinada às folhas. O limiar uniforme é $t\ge m-1-d$, ou $15-d$ quando $m=16$. Se a floresta obtida ao apagar o pivô tem cota certificada $B$, basta $t\ge\max(0,B-15-d)$. Os valores de $B$ computados chegam a 28 e são cotas suficientes. A prova combina o certificado da árvore original, o da floresta e a contagem dos rótulos que podem ocupar vagas. [Lema uniforme](Sumner_UniformPure.lean) · [Lema com floresta](Sumner_LeafCertificates.lean)

| Limiar | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| Pivôs rotulados | 109 | 22 | 36 | 75 | 24 | 22 | 68 | 35 | 107 | 60 | 54 | 49 | 333 |

Há 131 escolhas de pivô em 64 árvores para as quais toda quantidade de folhas está coberta, contando $t=0$ pelo certificado original. Nos 994 pivôs, a contagem dos pares positivos abaixo dos limiares dá 6.764. O impacto é substituir uma busca ilimitada por uma lista finita de valores em cada família. A identificação entre famílias isomorfas ou duais é usada para transportar provas. As contagens da tabela preservam os rótulos do catálogo. [Teorema indexado](Sumner_PureSitesAll.lean)

O gerador lê as árvores da [rodada 53](../53/README.md), calcula cotas por decomposição com as [regras da rodada 52](../52/port_search.py) e reutiliza certificados por isomorfismo ou inversão global. Lean confere a injetividade e as setas de cada transporte. O censo pode ser regenerado com `python3 make_thresholds.py --check`. A partir de `rodadas/09`, use `lake env python3 ../34/verify.py ../57` para compilar. A rodada 58 trata as lacunas dos limiares dois e três. [Suplemento de Mat](https://zenodo.org/records/24663659) · [Transferência na rodada 55](../55/Sumner_PureLeafTransfer.lean) · [Verificação](verification.log)

**Validação em Lean 4.8.0.** A auditoria de 4 declarações encontrou somente os axiomas padrão na cadeia transitiva. O núcleo revalidou 19.155 declarações acrescentadas sobre os módulos de base já verificados.

Registro no Left to Solve como [nota pública 1293922](https://lefttosolve.com/api/desk/board?problem=SumnerUniversalTournamentConjecture.sumner_conjecture&since=1293921).
