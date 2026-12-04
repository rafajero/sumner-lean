# Rodada 41 · As 13 árvores restantes de ordem 12

Cada uma das 13 árvores orientadas das linhas 03 a 15 da lista de exceções da rodada 38 se imerge em **todo torneio de ordem pelo menos 22**. O Lean verificou um teorema para cada lista de setas, com os rótulos originais. A rodada 39 já havia certificado as linhas 01 e 02. [Treze teoremas](Sumner_Thirteen.lean) · [Árvores e certificados de grau](certificates.csv)

## Como os três casos cobrem os torneios

Basta trabalhar em um subtorneio de ordem 22. Em cada árvore, os vértices 2, 3 e 4 são folhas de 0. Em dez árvores as três setas entram em 0 e nas outras três elas saem de 0. Se todos os graus de entrada e de saída forem pelo menos 8, o lema de folhas da rodada 40 se aplica com $n=12$ e $r=3$.

Se um vértice tem no máximo sete antecessores, tem pelo menos 14 sucessores. O certificado de saída coloca nele o pivô indicado na tabela. O caso de no máximo sete sucessores usa o certificado de entrada. Para cada pivô, o Lean confere o espaço suficiente para imergir as componentes e a transferência para as setas da árvore rotulada. [Lema para ordem 12](Sumner_DeferredTwelve.lean)

Com os resultados das rodadas 32, 33, 36, 38 e 39, o número de classes ainda sem certificado no censo de ordem 12 cai de 15 para zero. A enumeração das 492.180 classes de ordem 12, contando uma vez cada classe de isomorfismo e distinguindo a inversão quando apropriado, permanece uma verificação finita em Python. Os 13 novos teoremas quantificam sobre todos os torneios hospedeiros. O preprint de Mat já cobria a ordem 12 computacionalmente. [Censo do projeto](../38/README.md) · [Mat, ordens até 13](https://doi.org/10.5281/zenodo.24636399)

## Reprodução

Na pasta `rodadas/09`, execute `lake env python3 ../34/verify.py ../41` e `python3 ../41/make_proofs.py --check`. O segundo comando recompõe as duas regras de pivô, as três folhas e os arquivos de saída a partir do censo anterior. O Lean 4.8.0 conferiu os axiomas de 14 declarações e revalidou 2.241 declarações pelo núcleo. Surgiram apenas `propext`, `Classical.choice` e `Quot.sound`. [Auditoria](Sumner_Audit41.lean) · [Log](verification.log)

O caso 03 tem espinha alternada e três folhas em cada extremidade. Permitir quantidades independentes de folhas nas duas extremidades dá o próximo alvo paramétrico.

Registro no Left to Solve como [nota pública 1236691](https://lefttosolve.com/api/desk/board?problem=SumnerUniversalTournamentConjecture.sumner_conjecture&since=1236690).
