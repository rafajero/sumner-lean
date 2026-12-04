# Rodada 52 · A árvore de quatro ramos de Mat

O alvo geral de Sumner é a cota $2n-2$ para toda árvore orientada com $n\ge 2$ vértices. Para a árvore rotulada `c16-028385219`, provamos em Lean que qualquer torneio com pelo menos 30 vértices a contém. Em um torneio de ordem 30, qualquer seta $x\to y$ com graus de saída 15 e 14, respectivamente, pode receber a seta original $0\to8$. Os outros 28 vértices do torneio podem ter graus arbitrários. [Teoremas pilot e marked](Sumner_PortPilot.lean) · [Árvore e certificado de Mat](seed.json) · [Artigo e suplemento](https://zenodo.org/records/24663659)

Fixados os dois pivôs, cada um divide os 28 vértices restantes em dois conjuntos de 14. A matriz de interseções tem entradas $t,14-t,14-t,t$, com $0\le t\le14$. Uma mesma ordem coloca os quatro ramos nas quinze configurações. A prova desconta somente o número de vértices efetivamente ocupados em cada etapa. [Lema das tabelas e dos graus](Sumner_PortTables.lean) · [Quinze tabelas](tables.csv)

| Ordem de colocação | Tamanho do ramo | Cota provada para o ramo | Vagas ainda garantidas |
| --- | ---: | ---: | ---: |
| Sucessores de 0 | 7 | 11 | 14 |
| Predecessores de 8 | 5 | 7 | 7 |
| Predecessores de 0 | 1 | 1 | 2 |
| Sucessores de 8 | 1 | 1 | 1 |

Mat usa a cota 9 para o ramo de sete vértices. A cota 11 demonstrada aqui também cabe nas 14 vagas. Se algum grau de saída estiver fora de $\{14,15\}$, um dos pivôs 1, 2, 3 ou 6 da árvore garante a imersão. Se todos estiverem nesse conjunto, o lema da seta entre pivôs fornece os graus prescritos. A passagem a torneios maiores segue por restrição a 30 vértices. [Provas para as florestas rotuladas](Sumner_PortPilotPieces.lean) · [Lema de alocação](Sumner_PortOrders.lean)

Reaproveitamos a política adaptativa da rodada 51, os lemas de imersão de florestas e contagem de graus do projeto e as operações sobre conjuntos finitos da Mathlib 4.8.0. A busca em Python gera certificados cujas injeções, setas e desigualdades o Lean verifica. O caso de ordem 16 já pertence à prova computacional de Mat. O próximo passo desta investigação é aplicar o argumento às outras fichas com os mesmos graus residuais. [Rodada 51](../51/README.md) · [Certificados de base](Sumner_PortSmall.lean)

Para reproduzir as tabelas e os certificados, execute `python3 make_pilot.py --check` nesta pasta. A partir de `rodadas/09`, execute `lake env python3 ../34/verify.py ../52` para compilar e revalidar os teoremas. [Log de verificação](verification.log)

**Validação em Lean 4.8.0.** A auditoria de 11 declarações encontrou somente os axiomas padrão. O núcleo revalidou 2.866 declarações da cadeia de dependências.

Registro no Left to Solve como [nota pública 1270333](https://lefttosolve.com/api/desk/board?problem=SumnerUniversalTournamentConjecture.sumner_conjecture&since=1270332).
