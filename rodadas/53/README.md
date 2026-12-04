# Rodada 53 · As 72 árvores de Mat com graus residuais 14 e 15

Cada uma das 72 árvores deste lote, com seus 16 rótulos e 15 setas originais, ocorre em todo torneio com pelo menos 30 vértices. A formalização `all_universal` abrange exatamente os 72 registros ordinários `adaptive-packing` de Mat cujo conjunto de graus residuais é $\{14,15\}$. A árvore da rodada 52 integra esse total. O alvo geral continua sendo a cota $2n-2$ para toda árvore orientada com $n\ge2$. Mat já verificou computacionalmente a ordem 16 inteira. [Teorema do lote](Sumner_PortBatch.lean) · [Registros originais](records.jsonl) · [Artigo e suplemento de Mat](https://zenodo.org/records/24663659)

**Fixação da seta original.** Para cada árvore usamos a seta da ficha correspondente ao par ordenado $(15,14)$. Em um torneio de ordem 30 quase regular, onde todo grau de saída é 14 ou 15, podemos prescrever qualquer seta $x\to y$ desses graus para a imagem da seta da árvore. Para 62 das 72 árvores, os graus dos demais vértices do torneio são livres. Para as dez restantes, a prova marcada se aplica a qualquer seta em qualquer torneio de semigrau mínimo pelo menos 14. Essa última hipótese exige pelo menos 14 predecessores e 14 sucessores de cada vértice. [Teorema all_near_regular e dez aplicações](Sumner_PortRegularAll.lean) · [Resultados por árvore](results.csv)

**Duas folhas reservadas.** Nas dez árvores, retiramos duas folhas ligadas a pais distintos no mesmo sentido, preservando a seta que queremos fixar. A partir dessa seta, embutimos um núcleo de 14 vértices. Cada pai ainda tem pelo menos um vizinho livre na direção necessária. A direção da seta entre os dois pais garante que ao menos um deles tenha dois vizinhos livres. Portanto há escolhas distintas para as duas folhas. O lema vale com núcleo de ordem arbitrária e exige semigrau mínimo pelo menos igual ao tamanho do núcleo. [Lema de extensão com seta prescrita](Sumner_PortMarkedLeaves.lean) · [Construção do núcleo da rodada 45](../45/Sumner_SeededCore.lean)

**Certificados das fichas e prova em torneios arbitrários.** Para as 72 fichas, `all_marked` também verifica que os quatro orçamentos de floresta publicados implicam a conclusão marcada para toda seta de graus 15 e 14. A hipótese sobre esses orçamentos é explícita nesse teorema. As conclusões `all_universal` e `all_near_regular` têm provas independentes desse pressuposto. Para a conclusão universal, o gerador encontrou os seguintes argumentos. [Ficha por ficha](results.csv) · [Geração dos certificados](make_batch.py)

| Argumento que conclui a imersão universal | Árvores |
| --- | ---: |
| Quatro vizinhanças na configuração residual e um pivô nos demais graus, incluindo o piloto | 29 |
| Escolha da seta e dos pivôs segundo o par de graus | 37 |
| Critérios de um pivô | 2 |
| Colocação sucessiva a partir de um vértice de grau controlado | 4 |
| **Total** | **72** |

A seleção parte do arquivo `work/round9-n16/final/proofs.jsonl`, SHA-256 `af993c0ae0541227762a835ced0b332d875709715a5a3fdca5c09a84374afb2d`. Ele contém 492 fichas adaptativas ordinárias e sete aumentadas entre 2.506 registros suplementares. A extração das 72 linhas conserva os bytes e a ordem da fonte. Uma leitura independente do código Lean confere as 1.080 setas com as fichas originais, verifica a conexidade de cada árvore e compara os pivôs e a ordem do catálogo. O Lean verifica as injeções, as setas e os orçamentos que entram nas provas incondicionais. Os métodos reaproveitam as rodadas 41, 45, 49 e 52 e lemas de conjuntos finitos da Mathlib. Um próximo teste é a passagem a 17 vértices pela adição de uma folha ao piloto. [Cotas recursivas](../41/README.md) · [Crescimento por graus](../49/README.md) · [Piloto](../52/README.md)

Nesta pasta, execute `python3 make_batch.py --check` e `python3 make_marked.py --check`. Para confirmar também a seleção no arquivo integral, acrescente `--ledger CAMINHO/para/proofs.jsonl` ao primeiro comando. A partir de `rodadas/09`, execute `lake env python3 ../34/verify.py ../53`. [Log de verificação](verification.log)

**Validação em Lean 4.8.0.** A auditoria de 78 declarações encontrou somente os axiomas padrão. O núcleo revalidou 12.270 declarações da cadeia de dependências.

Registro no Left to Solve como [nota pública 1274213](https://lefttosolve.com/api/desk/board?problem=SumnerUniversalTournamentConjecture.sumner_conjecture&since=1274212).
