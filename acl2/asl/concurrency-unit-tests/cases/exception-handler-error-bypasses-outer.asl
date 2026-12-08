type Signal of exception {payload: integer};

func main() => integer
begin
    try
        try
            throw Signal {payload = 1};
        catch
            when Signal => assert FALSE;
        end;
    catch
        when Signal => return 91;
        otherwise => return 92;
    end;
    return 99;
end;
