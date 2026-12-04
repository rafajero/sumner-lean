# Rodada 36 · Terceiro ciclo

| Opção considerada após a rodada 35 | Prioridade | Impacto | Decisão |
|---|---|---|---|
| Transformar o critério dos graus num teste com prova em Lean e certificar os 38 casos pendentes | Máxima | Alto | Concluída |
| Procurar no menor caso com vários pivôs um argumento que valha para infinitas árvores | Alta | Potencial alto | Concluída para os dois lados iguais |
| Expandir a tabela de cobertura por mais uma ordem | Média | Médio | Adiada |

O alvo continua sendo a cota $2n-2$ para todas as árvores orientadas de ordem $n\ge2$.

## Uma família infinita em $2n-5$

Tome $x\to z\to y$ e acrescente $t$ folhas que recebem uma seta de $x$ e $t$ folhas que apontam para $y$, com $t\ge1$. A árvore tem $n=2t+3$ vértices. **Todo torneio de ordem pelo menos $4t+1=2n-5$ contém essa árvore.** Para $t=2$, bastam nove vértices. A rodada 33 dava $2n-4$ para toda a família com lados arbitrários, inclusive vazios. A otimalidade individual destas novas cotas fica em aberto. [Prova de paridade](Sumner_BalancedPivot.lean) · [Rotulações da rodada 33](../33/Sumner_SubdividedLabels.lean)

Escolha um subtorneio de ordem $4t+1$. A soma dos graus de saída é $(4t+1)2t$, que é par. Como o número de vértices é ímpar, algum vértice $v$ tem grau de saída par. Se um dos graus de $v$ é pelo menos $2t+2$, usamos $v$ como um centro da árvore. Por exemplo, entre $2t+2$ predecessores há um vértice que domina $t+1$ deles. Um serve de intermediário e $t$ servem de folhas. Ainda sobram $t$ predecessores para as folhas do outro centro. A inversão resolve o caso de grau de saída grande. Nos demais casos, o grau de entrada e o de saída de $v$ são ambos $2t$. Usamos $v$ como intermediário e escolhemos uma estrela de $t$ folhas em cada vizinhança, no sentido apropriado.

## Os 38 casos rotulados

Cada linha do arquivo original recebeu um **teorema Lean incondicional de imersão no limite indicado**. A árvore de sete vértices ganhou uma segunda prova da cota nove. As quatro lagartas de ordem dez tratadas na rodada 33 agora cabem em qualquer torneio com pelo menos **16**, frente aos 18 de Sumner. A igualdade das listas de setas com as definições antigas é verificada em Lean. [38 teoremas](Sumner_PivotCases.lean) · [Conexão explícita às cinco definições anteriores](Sumner_PivotLabels.lean) · [Cota, pivôs e graus de cada linha](pivot_cases.csv)

| Ordem da árvore | Casos do critério antigo | Com a cota de Sumner ou melhor | Estritamente abaixo de Sumner |
|---:|---:|---:|---:|
| 7 | 2 | 2 | 2 |
| 8 | 4 | 4 | 4 |
| 9 | 8 | 8 | 6 |
| 10 | 24 | 24 | 22 |
| **Total** | **38** | **38** | **34** |

Para os limites certificados para as componentes e todos os pivôs testados, 16 das 38 árvores precisam de mais de um pivô para atingir a menor ordem que **este método** encontrou. O cálculo parte de caminhos dirigidos, usa a união disjunta de ramos e escolhe os melhores pivôs recursivamente nos pedaços menores. Para a árvore inteira, testa todas as raízes em conjunto. O gerador confere as cotas nos menores hospedeiros a partir de $n$. Uma lista de graus que sobrevive ao teste não certifica que exista um torneio que evite a árvore. A exaustividade considerada aqui diz respeito às 38 linhas de entrada. [Dados de origem](../32/remaining.csv) · [Censo reproduzível](classify_pivots.py)

A busca percorre listas de graus em ordem crescente e exige as desigualdades dos prefixos e o total de arestas. O Lean demonstra que toda lista de graus admissível fornece um ramo aceito. Logo, o retorno falso sustenta a conclusão positiva de imersão. Uma janela de graus que já basta pode dispensar a busca. O programa Python conferiu a busca recursiva contra programação dinâmica por graus permitidos. O gerador recompõe os 38 teoremas a partir das arestas originais e o Lean confere cada aplicação, incluindo injetividade e preservação das arestas. Nenhum resultado numérico de Python entra como axioma. [Busca com prova de correção](Sumner_ScoreSearch.lean) · [Regras de certificação](Sumner_PivotPieces.lean) · [Gerador](make_certificates.py)

## Verificação e próximo obstáculo

Lean 4.8.0 e Mathlib do projeto. Conferimos 81 fontes Lean anteriores, o verificador e a tabela original contra o [commit da rodada 35](https://github.com/rafajero/sumner-lean/commit/cf201a68ff5322266fc51ef71f104ecca5e11b3c). O script recompila a cadeia de dependências, confere 49 declarações com `#print axioms`, revalida 2.298 declarações pelo núcleo e reproduz todos os certificados e a tabela. Os únicos axiomas encontrados foram `propext`, `Classical.choice` e `Quot.sound`. [Auditoria](Sumner_Audit36.lean) · [Transcrição da verificação](verification.log)

```sh
cd rodadas/09
lake env python3 ../34/verify.py ../36
```

O teste numérico segue o lema 2 do trabalho de Ahmet Tahir Mat, que também registra cálculos na cota clássica até ordem 16. Consultamos a exposição e as referências de Mat, Dross e Havet, Ai e Lian, as formalizações anteriores do projeto e a Mathlib. A prioridade bibliográfica da cota específica para os dois centros equilibrados permanece indeterminada aqui. [Mat e os certificados por pivô](https://doi.org/10.5281/zenodo.24663659) · [Dross e Havet](https://arxiv.org/abs/1812.05167) · [Ai e Lian](https://arxiv.org/abs/2608.11667)

Uma continuação concreta é a árvore com $t+1$ folhas num centro e $t$ no outro. Na ordem candidata $4t+3=2n-5$, um torneio regular tem todos os graus de saída $2t+1$. Com as cotas elementares das estrelas, esse valor escapa aos intervalos dos dois centros e do intermediário. A orientação das arestas entre as duas vizinhanças pode fornecer a informação adicional.
