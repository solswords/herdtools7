type Signal of exception {payload: integer};

func main() => integer
begin
    try
        assert FALSE;
    catch
        when Signal => return 91;
        otherwise => return 92;
    end;
    return 99;
end;
