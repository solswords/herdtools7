func main() => integer
begin
    assert RoundTowardsZero(-1.5) == -1;
    assert RoundTowardsZero(-0.25) == 0;
    assert RoundTowardsZero(0.0) == 0;
    assert RoundTowardsZero(0.25) == 0;
    assert RoundTowardsZero(1.5) == 1;
    assert RoundTowardsZero(2.0) == 2;
    return 0;
end;
